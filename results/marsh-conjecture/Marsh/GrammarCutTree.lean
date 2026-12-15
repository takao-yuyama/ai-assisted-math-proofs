import Marsh.ConcreteSupports
import Marsh.ReturnForks

/-! The finite heavy-path model constructed from a particular successful Aho
derivation. All vertices are actual occurrences in the original finite tree.
The extra edges for a push go to the individually marked first returns. -/
namespace Marsh.GrammarCutTree

open Marsh.ReturnReplay Marsh.MarkedDerivation Marsh.ConcreteSupports Marsh.ReturnForks Set
universe u v z
variable {N : Type u} {F : Type v} {T : Type z} {G : Grammar N F T}

def allAt {a : N} {σ : List F} {w : List T} (d : Tree G a σ w) (o : ℕ) : List (Located G) :=
  located o d :: match d with
    | .finish _ => []
    | .pass _ c | .push _ c | .pop _ c => allAt c o
    | @Tree.branch _ _ _ _ _ _ _ _ u _ _ l r => allAt l o ++ allAt r (o+u.length)

def allOf (p : Located G) := allAt p.2.tree p.1

theorem here_mem {a : N} {σ : List F} {w : List T} (d : Tree G a σ w) (o : ℕ) :
    located o d ∈ allAt d o := by cases d <;> simp [allAt]

theorem descendants_closed {a : N} {σ : List F} {w : List T} (d : Tree G a σ w) (o : ℕ)
    {x y : Located G} (hx : x ∈ allAt d o) (hy : y ∈ allOf x) : y ∈ allAt d o := by
  induction d generalizing o with
  | finish hr => simp only [allAt,List.mem_singleton] at hx; subst x; exact hy
  | pass hr c ih | push hr c ih | pop hr c ih =>
    rcases List.mem_cons.mp hx with rfl | h
    · exact hy
    · exact List.mem_cons_of_mem _ (ih _ h)
  | branch _ l r ihl ihr =>
    rcases List.mem_cons.mp hx with rfl | h
    · exact hy
    · apply List.mem_cons_of_mem
      rcases List.mem_append.mp h with h | h
      · exact List.mem_append_left _ (ihl _ h)
      · exact List.mem_append_right _ (ihr _ h)

theorem slots_are_occurrences {a : N} {σ : List F} {w : List T} (d : Tree G a σ w) (o h : ℕ)
    {p : Located G} (hp : p ∈ slotsAt (d.frontier h) o) : p ∈ allAt d o := by
  induction d generalizing o h with
  | finish hr =>
    cases h with
    | zero =>
      simp [Tree.frontier,slotsAt] at hp; exact hp.2 ▸ here_mem _ _
    | succ h =>
      have none (v : List T) (o : ℕ) : slotsAt (G:=G) (v.map Sum.inl) o = [] := by
        induction v generalizing o with
        | nil => rfl
        | cons _ _ ih => exact ih _
      simp [Tree.frontier,none] at hp
  | pass hr c ih | push hr c ih | pop hr c ih =>
    cases h with
    | zero =>
      simp [Tree.frontier,slotsAt] at hp; exact hp.2 ▸ here_mem _ _
    | succ h => exact List.mem_cons_of_mem _ (ih _ _ hp)
  | branch _ l r ihl ihr =>
    cases h with
    | zero =>
      simp [Tree.frontier,slotsAt] at hp; exact hp.2 ▸ here_mem _ _
    | succ h =>
      simp only [Tree.frontier,slots_append,Tree.spells,List.mem_append] at hp
      apply List.mem_cons_of_mem
      exact List.mem_append.mpr (hp.imp (fun h => ihl _ _ h) (fun h => ihr _ _ h))

def nextAt {a : N} {σ : List F} {w : List T} (d : Tree G a σ w) (o h : ℕ) : List (Located G) :=
  match d with
  | .finish _ | .pop _ _ => []
  | .pass _ c => [located o c]
  | @Tree.branch _ _ _ _ _ _ _ _ u _ _ l r => [located o l,located (o+u.length) r]
  | .push _ c => located o c :: (pieces (located o c)).filter (fun p => decide (h ≤ p.2.word.length))

def children (p : Located G) (h : ℕ) := nextAt p.2.tree p.1 h

theorem child_below {a : N} {σ : List F} {w : List T} (d : Tree G a σ w) {o h : ℕ}
    {j : Located G} (hc : j ∈ nextAt d o h) :
    j ∈ allAt d o ∧ j.2.tree.height < d.height := by
  cases d with
  | finish _ | pop _ _ => simp [nextAt] at hc
  | pass hr c =>
    simp [nextAt] at hc; subst j
    exact ⟨List.mem_cons_of_mem _ (here_mem _ _),Nat.lt_succ_self _⟩
  | branch _ l r =>
    simp [nextAt] at hc
    rcases hc with rfl | rfl
    · exact ⟨List.mem_cons_of_mem _ (List.mem_append_left _ (here_mem _ _)),Nat.lt_succ_of_le (Nat.le_max_left ..)⟩
    · exact ⟨List.mem_cons_of_mem _ (List.mem_append_right _ (here_mem _ _)),Nat.lt_succ_of_le (Nat.le_max_right ..)⟩
  | push hr c =>
    rcases List.mem_cons.mp hc with rfl | hslot
    · exact ⟨List.mem_cons_of_mem _ (here_mem _ _),Nat.lt_succ_self _⟩
    · obtain ⟨mem,_⟩ := List.mem_filter.mp hslot
      obtain ⟨_,_,_,_,hmark,_⟩ := slot_factor (p:=j.2) (j:=j.1) mem
      exact ⟨List.mem_cons_of_mem _ (slots_are_occurrences c o 1 mem),
        Nat.lt_succ_of_lt (c.return_height (n:=0) hmark)⟩

theorem child_support {a : N} {σ : List F} {w : List T} (d : Tree G a σ w)
    {o h : ℕ} {j : Located G} (hc : j ∈ nextAt d o h) :
    support j h ⊆ support (located o d) h ∧ ∀ I, IsRemovedTile (located o d) h I →
      ∃ J, IsRemovedTile j h J ∧ I ⊆ J := by
  cases d with
  | finish _ | pop _ _ => simp [nextAt] at hc
  | pass hr c =>
    simp [nextAt] at hc; subst j
    exact ⟨Subset.rfl,fun I old => ⟨I,old,Subset.rfl⟩⟩
  | @branch a b c σ u v hr l r =>
    have split := branch_split hr l r o
    simp [nextAt] at hc
    rcases hc with rfl | rfl
    · exact ⟨split.support_left h ▸ inter_subset_left,fun _ => split.tiles_left⟩
    · exact ⟨split.swap.support_left h ▸ inter_subset_left,fun _ => split.swap.tiles_left⟩
  | push hr c =>
    rcases List.mem_cons.mp hc with rfl | rest
    · refine ⟨?_,fun _ => push_tiles_upper hr c o h⟩
      rw [concrete_push_split]; exact subset_union_left
    · obtain ⟨hj,_⟩ := List.mem_filter.mp rest
      let j' : SlotType (located o c) := ⟨j,hj⟩
      exact ⟨push_lower_eq_inter hr c o h j' ▸ inter_subset_left,fun _ => push_tiles_lower hr c o h j'⟩

/-- Every vertex has the external Aho context at its actual grid offset. -/
theorem context_of_occurrence {a start : N} {σ initial : List F} {w : List T}
    (d : Tree G a σ w) {p : Located G} {l r : List T} (ct : Context G start initial a σ l r)
    (hp : p ∈ allAt d l.length) : ∃ l' r', p.1 = l'.length ∧
      l++w++r = l'++p.2.word++r' ∧ Context G start initial p.2.label p.2.stack l' r' := by
  induction d generalizing l r with
  | finish hr =>
    simp [allAt] at hp; subst p; exact ⟨_,_,rfl,rfl,ct⟩
  | pass hr c ih | push hr c ih | pop hr c ih =>
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨_,_,rfl,rfl,ct⟩
    · first | exact ih (.pass ct hr) hp | exact ih (.push ct hr) hp | exact ih (.pop ct hr) hp
  | @branch a b c σ u v hr dl dr ihl ihr =>
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨_,_,rfl,rfl,ct⟩
    · rcases List.mem_append.mp hp with hl | hr'
      · simpa only [List.append_assoc] using ihl (.left ct hr dr.derives) hl
      · have pos : p ∈ allAt dr (l++u).length := by simpa using hr'
        simpa only [List.append_assoc] using ihr (.right ct hr dl.derives) pos

noncomputable def kept (size : ℕ) (s : Set ℕ) : Finset ℕ := by
  classical
  exact (Finset.range size).filter (· ∈ s)

theorem kept_mono {size : ℕ} {s t : Set ℕ} (h : s ⊆ t) : kept size s ⊆ kept size t := by
  classical
  intro x hx
  obtain ⟨hx,hs⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hx,h hs⟩

abbrev Vertex {start : N} {w : List T} (d : Tree G start [] w) := Fin (allAt d 0).length

def pos {start : N} {w : List T} (d : Tree G start [] w) (i : Vertex d) : Located G :=
  (allAt d 0).get i

noncomputable def concreteTree {start : N} {w : List T} (d : Tree G start [] w) (hw : 0 < w.length)
    (h : ℕ) : CutTree (Vertex d) := by
  classical
  have hne : 0 < (allAt d 0).length := by cases d <;> simp [allAt]
  let root : Vertex d := ⟨0,hne⟩
  have rootPos : pos d root = located 0 d := by cases d <;> rfl
  exact {
    root := root
    Child := fun i j => pos d j ∈ children (pos d i) h
    height := fun i => (pos d i).2.tree.height
    lower := fun hij => (child_below _ hij).2
    mass := fun i => ((kept w.length (support (pos d i) h)).card : ℝ)/w.length
    root_mass := by
      rw [rootPos,initial_support]
      have all : kept w.length (body (located 0 d)) = Finset.range w.length := by
        ext x; simp [kept,body,located]
      rw [all,Finset.card_range,div_self (Nat.cast_ne_zero.mpr hw.ne')]
    mass_mono := fun hij => div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card
      (kept_mono (child_support _ hij).1))) (Nat.cast_nonneg _)
  }

theorem child_vertex {start : N} {w : List T} (d : Tree G start [] w) (hw : 0 < w.length)
    {h : ℕ} (i : Vertex d) {j : Located G} (hj : j ∈ children (pos d i) h) :
    ∃ k : Vertex d, pos d k = j ∧ (concreteTree d hw h).Child i k := by
  have hbelow := (child_below _ hj).1
  have member := descendants_closed d 0 (List.get_mem _ i) hbelow
  obtain ⟨k,hk⟩ := List.mem_iff_get.mp member
  change pos d k = j at hk
  exact ⟨k,hk,show pos d k ∈ children (pos d i) h from hk.symm ▸ hj⟩

theorem kept_body_bound (size : ℕ) (p : Located G) (h : ℕ) :
    (kept size (support p h)).card ≤ p.2.word.length := by
  classical
  have inc : kept size (support p h) ⊆ Finset.Ico p.1 (p.1+p.2.word.length) := by
    intro x hx
    exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hx).2.1
  simpa using Finset.card_le_card inc

theorem pop_kept_bound {a b : N} {f : F} {σ : List F} {w : List T}
    (hr : G (.pop a f b)) (c : Tree G b σ w) (size o h : ℕ) :
    (kept size (support (located o (.pop hr c)) h)).card ≤ h := by
  classical
  by_cases small : w.length ≤ h
  · exact (kept_body_bound ..).trans small
  have positive : w ≠ [] := by intro he; simp [he] at small
  have hole : located o c ∈ pieces (located o (.pop hr c)) := by
    simp [pieces,located,Tree.frontier,slotsAt,positive]
  have empty : support (located o (.pop hr c)) h = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact hx.2 (located o c) hole (le_of_lt (lt_of_not_ge small)) hx.1
  simp [empty,kept]

/-- For a normalized grammar this cap is one; arbitrary bounded terminal words
work too. A leaf bound is recomputed at that occurrence, independent of depth. -/
theorem concrete_leaf_mass {start : N} {w : List T} (d : Tree G start [] w) (hw : 0 < w.length)
    (h M : ℕ) (finish_cap : ∀ a u, G (.finish a u) → u.length ≤ M)
    (i : Vertex d) (leaf : (concreteTree d hw h).Leaf i) :
    (concreteTree d hw h).mass i ≤ ((max M h : ℕ):ℝ)/w.length := by
  have no (j : Located G) (hj : j ∈ children (pos d i) h) : False := by
    obtain ⟨k,_,edge⟩ := child_vertex d hw i hj
    exact leaf k edge
  change ((kept w.length (support (pos d i) h)).card : ℝ)/w.length ≤ _
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  generalize he : pos d i = p at no ⊢
  obtain ⟨o,⟨a,σ,v,tree⟩⟩ := p
  cases tree with
  | finish hr => exact (kept_body_bound ..).trans ((finish_cap _ _ hr).trans (Nat.le_max_left ..))
  | pop hr c => exact (pop_kept_bound hr c ..).trans (Nat.le_max_right ..)
  | pass hr c | push hr c => exact (no (located o c) (by simp [children,nextAt])).elim
  | branch hr l r => exact (no (located o l) (by simp [children,nextAt])).elim

theorem ancestor_tile {start : N} {w : List T} (d : Tree G start [] w) (hw : 0 < w.length)
    {h : ℕ} {i j : Vertex d} (below : (concreteTree d hw h).Below i j) {I : Set ℕ}
    (tile : IsRemovedTile (pos d i) h I) :
    ∃ J, IsRemovedTile (pos d j) h J ∧ I ⊆ J := by
  induction below with
  | refl => exact ⟨I,tile,Subset.rfl⟩
  | tail _ edge ih =>
    obtain ⟨K,hK,inc⟩ := ih
    obtain ⟨J,hJ,step⟩ := (child_support _ edge).2 K hK
    exact ⟨J,hJ,inc.trans step⟩

theorem vertex_context {start : N} {w : List T} (d : Tree G start [] w) (i : Vertex d) :
    ∃ l r, (pos d i).1 = l.length ∧ w = l++(pos d i).2.word++r ∧
      Context G start [] (pos d i).2.label (pos d i).2.stack l r := by
  simpa using context_of_occurrence d (l:=[]) (r:=[]) (.root : Context G start [] start [] [] [])
    (p:=pos d i) (List.get_mem _ i)

#print axioms pop_kept_bound
#print axioms concrete_leaf_mass
#print axioms ancestor_tile
#print axioms vertex_context

#print axioms concreteTree
#print axioms child_vertex
#print axioms context_of_occurrence

end Marsh.GrammarCutTree

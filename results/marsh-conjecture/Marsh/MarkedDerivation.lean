import Marsh.ReturnReplay

/-! Compute the actual first-return frontier on a fixed successful derivation.
Every hole stores its full concrete subtree. Depth counts the number of inherited
flags to consume; depth one at the empty stack represents the unpoppable bottom. -/
namespace Marsh.MarkedDerivation

open Marsh.ReturnReplay
universe u v z
variable {N : Type u} {F : Type v} {T : Type z} {G : Grammar N F T}

inductive Tree (G : Grammar N F T) : N → List F → List T → Type (max u v z)
  | finish {a w σ} : G (.finish a w) → Tree G a σ w
  | pass {a b σ w} : G (.pass a b) → Tree G b σ w → Tree G a σ w
  | branch {a b c σ x y} : G (.branch a b c) → Tree G b σ x → Tree G c σ y → Tree G a σ (x++y)
  | push {a b f σ w} : G (.push a b f) → Tree G b (f::σ) w → Tree G a σ w
  | pop {a b f σ w} : G (.pop a f b) → Tree G b σ w → Tree G a (f::σ) w

structure Packed (G : Grammar N F T) where
  label : N
  stack : List F
  word : List T
  tree : Tree G label stack word

abbrev Mark (G : Grammar N F T) := Sum T (Packed G)

def Mark.symbol : Mark G → Sum T N
  | .inl t => .inl t
  | .inr p => .inr p.label

def Mark.word : Mark G → List T
  | .inl t => [t]
  | .inr p => p.word

def Mark.record : Mark G → Piece T N
  | .inl t => .literal t
  | .inr p => .slot p.label p.word

theorem tree_of_derives {a : N} {σ : List F} {w : List T} (d : Derives G a σ w) :
    Nonempty (Tree G a σ w) := by
  induction d with
  | finish hr => exact ⟨.finish hr⟩
  | pass hr _ ih => exact ⟨.pass hr ih.some⟩
  | branch hr _ _ ihl ihr => exact ⟨.branch hr ihl.some ihr.some⟩
  | push hr _ ih => exact ⟨.push hr ih.some⟩
  | pop hr _ ih => exact ⟨.pop hr ih.some⟩

namespace Tree

theorem derives {a : N} {σ : List F} {w : List T} (d : Tree G a σ w) : Derives G a σ w := by
  induction d with
  | finish hr => exact .finish hr
  | pass hr _ ih => exact .pass hr ih
  | branch hr _ _ ihl ihr => exact .branch hr ihl ihr
  | push hr _ ih => exact .push hr ih
  | pop hr _ ih => exact .pop hr ih

def height {a : N} {σ : List F} {w : List T} : Tree G a σ w → ℕ
  | .finish _ => 0
  | .pass _ child | .push _ child | .pop _ child => child.height+1
  | .branch _ left right => max left.height right.height+1

def frontier {a : N} {σ : List F} {w : List T} (d : Tree G a σ w) (depth : ℕ) : List (Mark G) :=
  match depth with
  | 0 => [.inr ⟨a,σ,w,d⟩]
  | h+1 => match d with
    | @Tree.finish _ _ _ _ _ w _ _ => w.map Sum.inl
    | .pass _ child => child.frontier (h+1)
    | .branch _ left right => left.frontier (h+1) ++ right.frontier (h+1)
    | .push _ child => child.frontier (h+2)
    | .pop _ child => child.frontier h
termination_by structural d

def expand (k : ℕ) : Mark G → List (Mark G)
  | .inl t => [.inl t]
  | .inr p => p.tree.frontier k

theorem spells {a : N} {σ : List F} {w : List T} (d : Tree G a σ w) (n : ℕ) :
    (d.frontier n).flatMap Mark.word = w := by
  induction d generalizing n with
  | finish hr => cases n <;> simp [frontier, Mark.word, List.flatMap_map]
  | pass hr d ih | push hr d ih | pop hr d ih => cases n <;> simp [frontier,Mark.word,ih]
  | branch _ l r ihl ihr => cases n <;> simp [frontier,Mark.word,ihl,ihr]

/-- Two successive cuts of the *same* tree coincide mark by mark with one deeper
cut. This aligns both the independently branching continuations and the literals. -/
theorem successive_cuts {a : N} {σ : List F} {w : List T}
    (d : Tree G a σ w) (h k : ℕ) :
    d.frontier (h+k) = (d.frontier h).flatMap (expand k) := by
  induction d generalizing h with
  | @finish a w σ hr =>
    cases h with
    | zero => simp [frontier,expand]
    | succ n =>
      simp only [Nat.succ_add,frontier,List.flatMap_map]
      clear hr
      induction w with
      | nil => rfl
      | cons t rest ih => exact congrArg (Sum.inl t :: ·) ih
  | pass hr d ih =>
    cases h with
    | zero => simp [frontier,expand]
    | succ h => simpa only [Nat.succ_add,frontier] using ih (h+1)
  | push hr d ih =>
    cases h with
    | zero => simp [frontier,expand]
    | succ h => simpa only [Nat.succ_add,frontier] using ih (h+2)
  | pop hr d ih =>
    cases h with
    | zero => simp [frontier,expand]
    | succ h => simpa only [Nat.succ_add,frontier] using ih h
  | branch hr l r ihl ihr =>
    cases h with
    | zero => simp [frontier,expand]
    | succ h => simp only [Nat.succ_add,frontier,List.flatMap_append]; rw [← ihl, ← ihr]; simp [Nat.succ_add]

/-- All first-return copies inherit the identical concrete tail, even when
further pushes bearing the same flag occurred above it. -/
theorem return_stack {a : N} {σ : List F} {w : List T} (d : Tree G a σ w)
    {n : ℕ} {p : Packed G} (hp : Sum.inr p ∈ d.frontier n) :
    n ≤ σ.length ∧ p.stack = σ.drop n := by
  induction d generalizing n with
  | finish hr =>
    cases n with
    | zero => simp [frontier] at hp; simp [hp]
    | succ n => simp [frontier] at hp
  | pass hr d ih =>
    cases n with
    | zero => simp [frontier] at hp; simp [hp]
    | succ n => exact ih hp
  | branch hr l r ihl ihr =>
    cases n with
    | zero => simp [frontier] at hp; simp [hp]
    | succ n =>
      rcases List.mem_append.mp hp with hl | hr
      · exact ihl hl
      · exact ihr hr
  | push hr d ih =>
    cases n with
    | zero => simp [frontier] at hp; simp [hp]
    | succ n =>
      obtain ⟨hn,tail⟩ := ih (show _ ∈ d.frontier (n+2) from hp)
      exact ⟨by simpa using hn,by simpa using tail⟩
  | pop hr d ih =>
    cases n with
    | zero => simp [frontier] at hp; simp [hp]
    | succ n =>
      obtain ⟨hn,tail⟩ := ih (show _ ∈ d.frontier n from hp)
      exact ⟨by simpa using hn,by simpa using tail⟩

theorem bottom_has_no_return {a : N} {w : List T} (d : Tree G a [] w) (p : Packed G) :
    Sum.inr p ∉ d.frontier 1 := fun hp => by simpa using (d.return_stack hp).1

theorem return_height {a : N} {σ : List F} {w : List T} (d : Tree G a σ w)
    {n : ℕ} {p : Packed G} (hp : Sum.inr p ∈ d.frontier (n+1)) : p.tree.height < d.height := by
  induction d generalizing n with
  | finish _ => simp [frontier] at hp
  | pass hr d ih | push hr d ih =>
    exact Nat.lt_succ_of_lt (ih hp)
  | pop hr d ih =>
    cases n with
    | zero => simp [frontier] at hp; subst p; simp [height]
    | succ n => exact Nat.lt_succ_of_lt (ih hp)
  | branch _ l r ihl ihr =>
    rcases List.mem_append.mp hp with hl | hr
    · exact Nat.lt_succ_of_le ((ihl hl).le.trans (Nat.le_max_left ..))
    · exact Nat.lt_succ_of_le ((ihr hr).le.trans (Nat.le_max_right ..))

theorem above {a : N} {σ : List F} {w : List T} (d : Tree G a σ w)
    (ξ τ : List F) (hs : σ = ξ ++ τ) : Above G a ξ ((d.frontier ξ.length).map Mark.symbol) := by
  induction d generalizing ξ τ with
  | finish hr =>
    cases ξ with
    | nil => simp [frontier,Mark.symbol]; exact .hole _
    | cons f ξ => simpa [frontier,Mark.symbol,Function.comp_def] using Above.finish (ξ:=ξ) (f:=f) hr
  | pass hr d ih =>
    cases ξ with
    | nil => simp [frontier,Mark.symbol]; exact .hole _
    | cons f ξ => exact .pass hr (ih _ _ hs)
  | branch hr l r ihl ihr =>
    cases ξ with
    | nil => simp [frontier,Mark.symbol]; exact .hole _
    | cons f ξ => simpa [frontier,List.map_append] using Above.branch hr (ihl _ _ hs) (ihr _ _ hs)
  | @push a b f σ w hr d ih =>
    cases ξ with
    | nil => simp [frontier,Mark.symbol]; exact .hole _
    | cons g ξ => exact .push hr (ih (f::g::ξ) τ (congrArg (f::·) hs))
  | @pop a b f σ w hr d ih =>
    cases ξ with
    | nil => simp [frontier,Mark.symbol]; exact .hole _
    | cons g ξ =>
      obtain ⟨rfl,tail⟩ := List.cons.inj hs
      exact .pop hr (ih ξ τ tail)

theorem mark_valid {a : N} {σ : List F} {w : List T} (d : Tree G a σ w)
    {n : ℕ} : ∀ p ∈ (d.frontier n).map Mark.record, Piece.Valid G (σ.drop n) p := by
  intro piece filled
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp filled
  cases m with
  | inl => trivial
  | inr p =>
    have hs := (d.return_stack hm).2
    change Derives G p.label (σ.drop n) p.word
    rw [← hs]
    exact p.tree.derives

theorem marked_above {a : N} {f : F} {τ : List F} {w : List T} (d : Tree G a (f::τ) w) :
    Above G a [f] (((d.frontier 1).map Mark.record).map Piece.symbol) := by
  have eqMark (m : Mark G) : Piece.symbol (Mark.record m) = Mark.symbol m := by cases m <;> rfl
  rw [List.map_map, show (Piece.symbol ∘ Mark.record : Mark G → Sum T N) = Mark.symbol from funext eqMark]
  exact d.above [f] τ rfl

/-- For any representative suffix with the same profile and a successful
parent context, the bound applies to the *actual* concrete frontier. -/
theorem return_gap_bound {V : Type*} [SeminormedAddCommGroup V]
    (letter : T → V) (keep : N → List T → Bool) {h : ℕ} {a start : N} {f : F}
    {σ τ initial : List F} {l r witness w : List T} (d : Tree G a (f::σ) w)
    (same : profile G h σ = profile G h τ)
    (short : ∀ b v, Piece.slot b v ∈ (d.frontier 1).map Mark.record → keep b v = true → v.length ≤ h)
    (outside : Context G start initial a (f::τ) l r)
    (sound : ∀ v, Derives G start initial v → displacement letter v = 0)
    (hw : Derives G a (f::τ) witness)
    (M : ℝ) (bound : ∀ b, ‖displacement letter (canonicalWord G τ b)‖ ≤ M) :
    ‖displacement letter (((d.frontier 1).map Mark.record).flatMap (Piece.gap keep))‖ ≤
      ‖displacement letter witness‖ + (((d.frontier 1).map Mark.record).flatMap (Piece.pending keep)).length * M :=
  gap_bound_of_profile letter keep _ same (d.mark_valid (n:=1)) short d.marked_above outside sound hw M bound

/-- Every occurrence returned by the frontier operation is useful in its actual outer context. -/
theorem frontier_context {start a : N} {initial σ : List F} {l r w : List T}
    (d : Tree G a σ w) (outside : Context G start initial a σ l r)
    {n : ℕ} {p : Packed G} (hp : Sum.inr p ∈ d.frontier n) :
    ∃ l' r', Context G start initial p.label p.stack l' r' := by
  induction d generalizing n l r with
  | finish hr =>
    cases n with
    | zero => simp [frontier] at hp; subst p; exact ⟨_,_,outside⟩
    | succ n => simp [frontier] at hp
  | pass hr d ih =>
    cases n with
    | zero => simp [frontier] at hp; subst p; exact ⟨_,_,outside⟩
    | succ n => exact ih (.pass outside hr) hp
  | branch hr left right ihl ihr =>
    cases n with
    | zero => simp [frontier] at hp; subst p; exact ⟨_,_,outside⟩
    | succ n =>
      rcases List.mem_append.mp hp with h | h
      · exact ihl (.left outside hr right.derives) h
      · exact ihr (.right outside hr left.derives) h
  | push hr d ih =>
    cases n with
    | zero => simp [frontier] at hp; subst p; exact ⟨_,_,outside⟩
    | succ n => exact ih (.push outside hr) hp
  | pop hr d ih =>
    cases n with
    | zero => simp [frontier] at hp; subst p; exact ⟨_,_,outside⟩
    | succ n => exact ih (.pop outside hr) hp

theorem same_return_displacement {V : Type*} [AddCommGroup V] (letter : T → V)
    {start a : N} {initial σ : List F} {l r w : List T} (d : Tree G a σ w)
    (outside : Context G start initial a σ l r)
    (sound : ∀ u, Derives G start initial u → displacement letter u = 0)
    {n : ℕ} {p q : Packed G} (hp : Sum.inr p ∈ d.frontier n) (hq : Sum.inr q ∈ d.frontier n)
    (label : p.label = q.label) : displacement letter p.word = displacement letter q.word := by
  obtain ⟨left,right,c⟩ := d.frontier_context outside hp
  have stack := (d.return_stack hp).2.trans (d.return_stack hq).2.symm
  apply c.equal_displacement letter sound p.tree.derives
  rw [label,stack]
  exact q.tree.derives

end Tree

/-- Absolute left endpoints are accumulated from the actual word, including
the lengths of all intervening literals and empty returns. -/
def slotsAt : List (Mark G) → ℕ → List (ℕ × Packed G)
  | [], _ => []
  | .inl _ :: rest, offset => slotsAt rest (offset+1)
  | .inr p :: rest, offset =>
    if p.word = [] then slotsAt rest offset else (offset,p) :: slotsAt rest (offset+p.word.length)

theorem slot_factor {marks : List (Mark G)} {offset j : ℕ} {p : Packed G}
    (hx : (j,p) ∈ slotsAt marks offset) :
    ∃ l r, marks.flatMap Mark.word = l ++ p.word ++ r ∧
      j = offset+l.length ∧ Sum.inr p ∈ marks ∧ p.word ≠ [] := by
  induction marks generalizing offset with
  | nil => simp [slotsAt] at hx
  | cons m rest ih =>
    cases m with
    | inl t =>
      obtain ⟨l,r,fac,atPos,mem,ne⟩ := ih (offset:=offset+1) hx
      exact ⟨t::l,r,by simp [Mark.word,fac],by simp [atPos]; omega,List.mem_cons_of_mem _ mem,ne⟩
    | inr q =>
      by_cases he : q.word = []
      · simp [slotsAt,he] at hx
        obtain ⟨l,r,fac,atPos,mem,ne⟩ := ih hx
        exact ⟨l,r,by simp [Mark.word,he,fac],atPos,List.mem_cons_of_mem _ mem,ne⟩
      · simp only [slotsAt,he,↓reduceIte,List.mem_cons] at hx
        rcases hx with h | h
        · cases h
          exact ⟨[],rest.flatMap Mark.word,by simp [Mark.word],by simp,by simp,he⟩
        · obtain ⟨l,r,fac,atPos,mem,ne⟩ := ih h
          exact ⟨q.word++l,r,by simp [Mark.word,fac,List.append_assoc],
            by simp [atPos,Nat.add_assoc],List.mem_cons_of_mem _ mem,ne⟩

theorem slots_ordered (marks : List (Mark G)) (offset : ℕ) :
    (slotsAt marks offset).Pairwise (fun p q => p.1+p.2.word.length ≤ q.1) := by
  induction marks generalizing offset with
  | nil => simp [slotsAt]
  | cons m rest ih =>
    cases m with
    | inl t => exact ih _
    | inr p =>
      by_cases he : p.word = []
      · simpa [slotsAt,he] using ih offset
      · simp only [slotsAt,he,↓reduceIte,List.pairwise_cons]
        refine ⟨?_,ih _⟩
        rintro ⟨j,q⟩ hmem
        obtain ⟨l,_,_,atPos,_,_⟩ := slot_factor hmem
        change offset + p.word.length ≤ j
        omega

#print axioms Tree.same_return_displacement
#print axioms Tree.return_gap_bound
#print axioms slot_factor
#print axioms slots_ordered

#print axioms Tree.successive_cuts
#print axioms Tree.return_stack
#print axioms Tree.above

end Marsh.MarkedDerivation

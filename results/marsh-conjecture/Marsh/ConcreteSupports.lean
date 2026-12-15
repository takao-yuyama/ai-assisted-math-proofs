import Marsh.MarkedDerivation
import Marsh.ReturnSupports

/-! Exact support and containment identities for a push in an actual finite
successful derivation, with first returns kept as individually labelled intervals. -/
namespace Marsh.ConcreteSupports

open Marsh.ReturnReplay Marsh.MarkedDerivation Set
open Marsh.ReturnSupports
universe u v z
variable {N : Type u} {F : Type v} {T : Type z} {G : Grammar N F T}

abbrev Located (G : Grammar N F T) := ℕ × Packed G

def body (p : Located G) : Set ℕ := Ico p.1 (p.1+p.2.word.length)

theorem slots_append (xs ys : List (Mark G)) (offset : ℕ) :
    slotsAt (xs++ys) offset = slotsAt xs offset ++ slotsAt ys (offset+(xs.flatMap Mark.word).length) := by
  induction xs generalizing offset with
  | nil => simp [slotsAt]
  | cons m xs ih =>
    cases m with
    | inl t => simpa [slotsAt,Mark.word,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (offset+1)
    | inr p =>
      by_cases h : p.word = []
      · simpa [slotsAt,Mark.word,h] using ih offset
      · simp [slotsAt,Mark.word,h,ih,Nat.add_assoc]

theorem no_slots_empty {ms : List (Mark G)} {offset : ℕ} (h : ms.flatMap Mark.word = []) :
    slotsAt ms offset = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  rintro ⟨i,p⟩ hp
  obtain ⟨l,r,hw,_,_,hne⟩ := slot_factor hp
  rw [h] at hw
  simpa [hne] using hw.symm

/-- Literal positions survive expansion untouched, and a zero-length middle
subtree cannot contain any positive-length lower return. -/
theorem nested_slots (ms : List (Mark G)) (k offset : ℕ) :
    slotsAt (ms.flatMap (Tree.expand k)) offset =
    (slotsAt ms offset).flatMap (fun p => slotsAt (p.2.tree.frontier k) p.1) := by
  induction ms generalizing offset with
  | nil => simp [slotsAt]
  | cons m ms ih =>
    cases m with
    | inl t => simpa [Tree.expand,slotsAt] using ih (offset+1)
    | inr p =>
      by_cases h : p.word = []
      · have empty := no_slots_empty (offset:=offset) ((p.tree.spells k).trans h)
        simpa [Tree.expand,slotsAt,h,slots_append,empty,Tree.spells] using ih offset
      · simp [Tree.expand,slotsAt,h,slots_append,Tree.spells,ih]

theorem factor_bounds {ms : List (Mark G)} {base : ℕ} {p : Located G} (hp : p ∈ slotsAt ms base) :
    base ≤ p.1 ∧ p.1+p.2.word.length ≤ base+(ms.flatMap Mark.word).length ∧ 0 < p.2.word.length := by
  obtain ⟨l,r,hw,off,_,ne⟩ := slot_factor (p:=p.2) (j:=p.1) hp
  have lengths := congrArg List.length hw
  simp only [List.length_append] at lengths
  have pos : 0 < p.2.word.length := List.length_pos_iff.mpr ne
  omega

private theorem pair_order {α : Type*} {R : α → α → Prop} {l : List α} {x y : α}
    (hl : l.Pairwise R) (hx : x ∈ l) (hy : y ∈ l) (hxy : x ≠ y) : R x y ∨ R y x := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    obtain ⟨h,ht⟩ := List.pairwise_cons.mp hl
    rcases List.mem_cons.mp hx with h₁ | hx <;> rcases List.mem_cons.mp hy with h₂ | hy
    · exact (hxy (h₁.trans h₂.symm)).elim
    · exact Or.inl (h₁ ▸ h y hy)
    · exact Or.inr (h₂ ▸ h x hx)
    · exact ih ht hx hy

theorem slot_disjoint {ms : List (Mark G)} {base : ℕ} {p q : Located G}
    (hp : p ∈ slotsAt ms base) (hq : q ∈ slotsAt ms base) (neq : p ≠ q) :
    Disjoint (body p) (body q) := by
  have ord := pair_order (slots_ordered ms base) hp hq neq
  apply Set.disjoint_left.mpr
  intro x h₁ h₂
  change p.1 ≤ x ∧ x < p.1+p.2.word.length at h₁
  change q.1 ≤ x ∧ x < q.1+q.2.word.length at h₂
  rcases ord with hpq | hqp <;> omega

def pieces (p : Located G) := slotsAt (p.2.tree.frontier 1) p.1

def support (p : Located G) (cutoff : ℕ) : Set ℕ :=
  {x | x ∈ body p ∧ ∀ j ∈ pieces p, cutoff ≤ j.2.word.length → x ∉ body j}

def IsRemovedTile (p : Located G) (cutoff : ℕ) (tile : Set ℕ) : Prop :=
  tile = (body p)ᶜ ∨ ∃ j ∈ pieces p, cutoff ≤ j.2.word.length ∧ tile = body j

theorem piece_inside {p j : Located G} (hj : j ∈ pieces p) :
    p.1 ≤ j.1 ∧ j.1+j.2.word.length ≤ p.1+p.2.word.length ∧ 0 < j.2.word.length := by
  simpa [Tree.spells] using factor_bounds hj

theorem body_inside {p j : Located G} (hj : j ∈ pieces p) : body j ⊆ body p := by
  obtain ⟨l,r,_⟩ := piece_inside hj
  exact Set.Ico_subset_Ico l r

theorem length_inside {p j : Located G} (hj : j ∈ pieces p) : j.2.word.length ≤ p.2.word.length := by
  obtain ⟨l,r,_⟩ := piece_inside hj
  omega

def located {a : N} {σ : List F} {w : List T} (offset : ℕ) (d : Tree G a σ w) : Located G :=
  (offset,⟨a,σ,w,d⟩)

theorem push_frontier {a b : N} {f : F} {σ : List F} {w : List T}
    (hr : G (.push a b f)) (d : Tree G b (f::σ) w) (o : ℕ) :
    pieces (located o (.push hr d)) = (pieces (located o d)).flatMap pieces := by
  change slotsAt (d.frontier (1+1)) o = (slotsAt (d.frontier 1) o).flatMap _
  rw [d.successive_cuts 1 1,nested_slots]
  rfl

def SlotType (p : Located G) := {i : Located G // i ∈ pieces p}

noncomputable def pushPartition (mid : Located G) (h : ℕ) :
    PushPartition ℕ (SlotType mid) (Located G) := by
  classical
  exact {
    whole := body mid
    middle := fun j => body j.val
    lower := fun j k => if k ∈ pieces j.val then body k else ∅
    LongMid := fun j => h ≤ j.val.2.word.length
    LongLow := fun j k => k ∈ pieces j.val ∧ h ≤ k.2.word.length
    middle_inside := fun j => body_inside j.property
    middle_disjoint := fun a b ne => slot_disjoint (ms:=mid.2.tree.frontier 1) (base:=mid.1)
      a.property b.property (fun h => ne (Subtype.ext h))
    lower_inside := by
      intro j k
      by_cases hk : k ∈ pieces j.val
      · simpa [hk] using body_inside hk
      · simp [hk]
    long_parent := fun _ _ hk => hk.2.trans (length_inside hk.1)
  }

theorem concrete_upper (mid : Located G) (h : ℕ) :
    (pushPartition mid h).upper = support mid h := by
  classical
  ext x
  simp [PushPartition.upper,pushPartition,support,SlotType]

theorem concrete_lower (mid : Located G) (h : ℕ) (j : SlotType mid) :
    (pushPartition mid h).continued j = support j.val h := by
  classical
  ext x
  simp [PushPartition.continued,pushPartition,support,SlotType,and_imp]
  grind

theorem concrete_parent {a b : N} {f : F} {σ : List F} {w : List T} (hr : G (.push a b f))
    (d : Tree G b (f::σ) w) (o h : ℕ) :
    (pushPartition (located o d) h).parent = support (located o (.push hr d)) h := by
  classical
  ext x
  simp only [PushPartition.parent,pushPartition,support,Set.mem_ofPred_eq,push_frontier]
  constructor
  · rintro ⟨hx,avoid⟩
    refine ⟨hx,?_⟩
    intro k hk hl
    obtain ⟨j,hj,hk'⟩ := List.mem_flatMap.mp hk
    simpa [hk'] using avoid (⟨j,hj⟩ : SlotType _) k ⟨hk',hl⟩
  · rintro ⟨hx,avoid⟩
    refine ⟨hx,?_⟩
    intro j k hk
    simpa [hk.1] using avoid k (List.mem_flatMap.mpr ⟨j.val,j.property,hk.1⟩) hk.2

/-- The exact disjoint support split is proved for a concrete Aho push, with
indices given by its actual positive-length middle returns. -/
theorem concrete_push_split {a b : N} {f : F} {σ : List F} {w : List T} (hr : G (.push a b f))
    (d : Tree G b (f::σ) w) (o h : ℕ) :
    support (located o (.push hr d)) h =
      support (located o d) h ∪ ⋃ j : SlotType (located o d), ⋃ (_ : h ≤ j.val.2.word.length), support j.val h := by
  rw [← concrete_parent,← concrete_upper]
  have hh (j : SlotType (located o d)) : (pushPartition (located o d) h).LongMid j ↔ h ≤ j.val.2.word.length := Iff.rfl
  simpa only [← concrete_lower,hh] using (pushPartition (located o d) h).partition

theorem isUpperTile_pushPartition_iff (mid : Located G) (h : ℕ) (I : Set ℕ) :
    (pushPartition mid h).IsUpperTile I ↔ IsRemovedTile mid h I := by
  classical
  simp [PushPartition.IsUpperTile,pushPartition,IsRemovedTile,SlotType,and_left_comm]

theorem isContinuedTile_pushPartition_iff (mid : Located G) (h : ℕ) (j : SlotType mid) (I : Set ℕ) :
    (pushPartition mid h).IsContinuedTile j I ↔ IsRemovedTile j.val h I := by
  classical
  simp [PushPartition.IsContinuedTile,pushPartition,IsRemovedTile]
  grind

theorem isParentTile_pushPartition_iff {a b : N} {f : F} {σ : List F} {w : List T} (hr : G (.push a b f))
    (d : Tree G b (f::σ) w) (o h : ℕ) (I : Set ℕ) :
    (pushPartition (located o d) h).IsParentTile I ↔ IsRemovedTile (located o (.push hr d)) h I := by
  classical
  simp only [PushPartition.IsParentTile,pushPartition,IsRemovedTile,push_frontier]
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨j,k,⟨hk,hl⟩,hi⟩
    exact ⟨k,List.mem_flatMap.mpr ⟨j.val,j.property,hk⟩,hl,by simpa [hk] using hi⟩
  · rintro ⟨k,hk,hl,rfl⟩
    obtain ⟨j,hj,hk⟩ := List.mem_flatMap.mp hk
    exact ⟨⟨j,hj⟩,k,⟨hk,hl⟩,by simp [hk]⟩

theorem push_lower_eq_inter {a b : N} {f : F} {σ : List F} {w : List T} (hr : G (.push a b f))
    (d : Tree G b (f::σ) w) (o h : ℕ) (j : SlotType (located o d)) :
    support j.val h = support (located o (.push hr d)) h ∩ body j.val := by
  rw [← concrete_parent,← concrete_lower]
  exact (pushPartition (located o d) h).continued_eq_inter j

theorem push_tiles_upper {a b : N} {f : F} {σ : List F} {w : List T} (hr : G (.push a b f))
    (d : Tree G b (f::σ) w) (o h : ℕ) {I : Set ℕ} (old : IsRemovedTile (located o (.push hr d)) h I) :
    ∃ J, IsRemovedTile (located o d) h J ∧ I ⊆ J := by
  obtain ⟨J,hJ,inc⟩ := (pushPartition (located o d) h).tile_into_upper
    ((isParentTile_pushPartition_iff hr d o h I).mpr old)
  exact ⟨J,(isUpperTile_pushPartition_iff _ _ _).mp hJ,inc⟩

theorem push_tiles_lower {a b : N} {f : F} {σ : List F} {w : List T} (hr : G (.push a b f))
    (d : Tree G b (f::σ) w) (o h : ℕ) (j : SlotType (located o d)) {I : Set ℕ}
    (old : IsRemovedTile (located o (.push hr d)) h I) : ∃ J, IsRemovedTile j.val h J ∧ I ⊆ J := by
  obtain ⟨J,hJ,inc⟩ := (pushPartition (located o d) h).tile_into_continued j
    ((isParentTile_pushPartition_iff hr d o h I).mpr old)
  exact ⟨J,(isContinuedTile_pushPartition_iff _ _ _ _).mp hJ,inc⟩

/-- Purely positional information at an ordinary binary production. -/
structure Split (parent left right : Located G) : Prop where
  whole : body parent = body left ∪ body right
  disjoint : Disjoint (body left) (body right)
  frontier : ∀ j, j ∈ pieces parent ↔ j ∈ pieces left ∨ j ∈ pieces right

theorem branch_split {a b c : N} {σ : List F} {u v : List T} (hr : G (.branch a b c))
    (left : Tree G b σ u) (right : Tree G c σ v) (o : ℕ) :
    Split (located o (.branch hr left right)) (located o left) (located (o+u.length) right) where
  whole := by
    ext x
    change (o ≤ x ∧ x < o+(u++v).length) ↔ (o ≤ x ∧ x < o+u.length) ∨ (o+u.length ≤ x ∧ x < o+u.length+v.length)
    simp only [List.length_append]; omega
  disjoint := by
    apply disjoint_left.mpr
    intro x hl hr
    exact (not_lt_of_ge hr.1) hl.2
  frontier := by
    intro j
    change j ∈ slotsAt (left.frontier 1 ++ right.frontier 1) o ↔ _
    rw [slots_append,Tree.spells,List.mem_append]; rfl

theorem Split.swap {p l r : Located G} (s : Split p l r) : Split p r l where
  whole := s.whole.trans (union_comm ..)
  disjoint := s.disjoint.symm
  frontier j := (s.frontier j).trans or_comm

theorem Split.support_left {p l r : Located G} (s : Split p l r) (h : ℕ) :
    support l h = support p h ∩ body l := by
  ext x
  constructor
  · rintro ⟨hx,avoid⟩
    refine ⟨⟨s.whole ▸ Or.inl hx,?_⟩,hx⟩
    intro j hj hl hm
    rcases (s.frontier j).mp hj with left | right
    · exact avoid j left hl hm
    · exact disjoint_left.mp s.disjoint hx (body_inside right hm)
  · rintro ⟨⟨_,avoid⟩,hx⟩
    exact ⟨hx,fun j hj => avoid j ((s.frontier j).mpr (Or.inl hj))⟩

theorem Split.support_partition {p l r : Located G} (s : Split p l r) (h : ℕ) :
    support p h = support l h ∪ support r h := by
  rw [s.support_left,s.swap.support_left,← inter_union_distrib_left,← s.whole]
  exact (inter_eq_left.mpr (fun _ hx => hx.1)).symm

theorem Split.tiles_left {p l r : Located G} (s : Split p l r) {h : ℕ} {I : Set ℕ}
    (old : IsRemovedTile p h I) : ∃ J, IsRemovedTile l h J ∧ I ⊆ J := by
  rcases old with rfl | ⟨j,hj,hl,rfl⟩
  · exact ⟨_,Or.inl rfl,compl_subset_compl.mpr (s.whole ▸ subset_union_left)⟩
  · rcases (s.frontier j).mp hj with left | right
    · exact ⟨_,Or.inr ⟨j,left,hl,rfl⟩,Subset.rfl⟩
    · exact ⟨_,Or.inl rfl,fun x hx hleft => disjoint_left.mp s.disjoint hleft (body_inside right hx)⟩

theorem initial_pieces {a : N} {w : List T} (d : Tree G a [] w) (o : ℕ) :
    pieces (located o d) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  rintro ⟨j,p⟩ hp
  obtain ⟨_,_,_,_,hslot,_⟩ := slot_factor hp
  exact d.bottom_has_no_return p hslot

theorem initial_support {a : N} {w : List T} (d : Tree G a [] w) (o h : ℕ) :
    support (located o d) h = body (located o d) := by
  ext x; simp [support,initial_pieces]

#print axioms push_lower_eq_inter
#print axioms push_tiles_lower
#print axioms branch_split
#print axioms Split.support_partition
#print axioms initial_support

#print axioms nested_slots
#print axioms concrete_push_split

end Marsh.ConcreteSupports

import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Data.Set.Lattice.Disjoint

/-! Set identities for one push in the first-return tree. Positions can be the
discrete letters of a word, so endpoints do not need an overlap convention.
The upper child and a continued child have different return frontiers. -/
namespace Marsh.ReturnSupports

open Set
universe u v z
variable {P : Type u} {J : Type v} {K : Type z}

structure PushPartition (P : Type u) (J : Type v) (K : Type z) where
  whole : Set P
  middle : J → Set P
  lower : J → K → Set P
  LongMid : J → Prop
  LongLow : J → K → Prop
  middle_inside : ∀ j, middle j ⊆ whole
  middle_disjoint : Pairwise (fun i j => Disjoint (middle i) (middle j))
  lower_inside : ∀ j k, lower j k ⊆ middle j
  long_parent : ∀ j k, LongLow j k → LongMid j

namespace PushPartition

variable (D : PushPartition P J K)

def parent : Set P := {x | x ∈ D.whole ∧ ∀ j k, D.LongLow j k → x ∉ D.lower j k}
def upper : Set P := {x | x ∈ D.whole ∧ ∀ j, D.LongMid j → x ∉ D.middle j}
def continued (j : J) : Set P := {x | x ∈ D.middle j ∧ ∀ k, D.LongLow j k → x ∉ D.lower j k}

theorem upper_subset : D.upper ⊆ D.parent := by
  rintro x ⟨hx, avoid⟩
  exact ⟨hx, fun j k hk hmem => avoid j (D.long_parent j k hk) (D.lower_inside j k hmem)⟩

theorem continued_eq_inter (j : J) : D.continued j = D.parent ∩ D.middle j := by
  ext x
  constructor
  · rintro ⟨hx, avoid⟩
    refine ⟨⟨D.middle_inside j hx, ?_⟩, hx⟩
    intro i k hl hi
    by_cases h : j = i
    · subst i; exact avoid k hl hi
    · exact Set.disjoint_left.mp (D.middle_disjoint h) hx (D.lower_inside i k hi)
  · rintro ⟨⟨_, avoid⟩, hx⟩
    exact ⟨hx, fun k hk => avoid j k hk⟩

theorem short_mid_retained (j : J) (hj : ¬ D.LongMid j) : D.middle j ⊆ D.upper := by
  intro x hx
  refine ⟨D.middle_inside j hx, ?_⟩
  intro i hi hmem
  have h : j ≠ i := fun e => hj (e ▸ hi)
  exact Set.disjoint_left.mp (D.middle_disjoint h) hx hmem

/-- Short middle returns are counted by the upper child. Only the long returns
may contribute extra terms, and that set of indices can have arbitrary size. -/
theorem partition :
    D.parent = D.upper ∪ ⋃ j, ⋃ (_ : D.LongMid j), D.continued j := by
  classical
  ext x
  constructor
  · intro hx
    by_cases h : ∃ j, D.LongMid j ∧ x ∈ D.middle j
    · obtain ⟨j, hl, hj⟩ := h
      right
      exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hl, (D.continued_eq_inter j).symm ▸ ⟨hx,hj⟩⟩⟩
    · exact Or.inl ⟨hx.1, fun j hj hm => h ⟨j,hj,hm⟩⟩
  · rintro (hx | hx)
    · exact D.upper_subset hx
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      obtain ⟨_, hc⟩ := mem_iUnion.mp hj
      rw [D.continued_eq_inter] at hc
      exact hc.1

theorem upper_continued_disjoint {j : J} (hj : D.LongMid j) : Disjoint D.upper (D.continued j) :=
  Set.disjoint_left.mpr (fun _ hu hc => hu.2 j hj hc.1)

theorem continued_pairwise : Pairwise (fun i j => Disjoint (D.continued i) (D.continued j)) := by
  intro i j h
  exact (D.middle_disjoint h).mono (fun _ hx => hx.1) (fun _ hx => hx.1)

/-- Removed positions are recorded by separate tiles even when two adjacent
tiles touch geometrically. The exterior is also a tile. -/
def IsParentTile (I : Set P) : Prop :=
  I = D.wholeᶜ ∨ ∃ j k, D.LongLow j k ∧ I = D.lower j k

def IsUpperTile (I : Set P) : Prop :=
  I = D.wholeᶜ ∨ ∃ j, D.LongMid j ∧ I = D.middle j

def IsContinuedTile (j : J) (I : Set P) : Prop :=
  I = (D.middle j)ᶜ ∨ ∃ k, D.LongLow j k ∧ I = D.lower j k

/-- Every old tile has a single containing new tile in the upper child. -/
theorem tile_into_upper {I : Set P} (old : D.IsParentTile I) :
    ∃ I', D.IsUpperTile I' ∧ I ⊆ I' := by
  rcases old with rfl | ⟨j,k,hl,rfl⟩
  · exact ⟨_, Or.inl rfl, Subset.rfl⟩
  · exact ⟨_, Or.inr ⟨_, D.long_parent j k hl, rfl⟩, D.lower_inside j k⟩

/-- The same individual-containment assertion in *any* continued child. -/
theorem tile_into_continued (j : J) {I : Set P} (old : D.IsParentTile I) :
    ∃ I', D.IsContinuedTile j I' ∧ I ⊆ I' := by
  rcases old with rfl | ⟨i,k,hl,rfl⟩
  · exact ⟨_, Or.inl rfl, compl_subset_compl.mpr (D.middle_inside j)⟩
  · by_cases he : i = j
    · subst i
      exact ⟨_, Or.inr ⟨_,hl,rfl⟩, Subset.rfl⟩
    · refine ⟨_, Or.inl rfl, ?_⟩
      intro x hx hj
      exact Set.disjoint_left.mp (D.middle_disjoint he) (D.lower_inside i k hx) hj

#print axioms partition
#print axioms tile_into_continued

end PushPartition
end Marsh.ReturnSupports

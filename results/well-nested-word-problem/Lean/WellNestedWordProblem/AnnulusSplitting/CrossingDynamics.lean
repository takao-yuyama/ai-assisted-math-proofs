import WNGeometryNorthSouth

/-! A forward invariant ideal corner containing a point other than the
repelling pole must contain the attracting pole. -/

namespace WellNestedWordProblem.Geometry.RayBoundary

open Set WellNestedWordProblem.Geometry.TriangleCore
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)

attribute [local instance] Electric.Combing.toGroup

variable {G T : Type} [GroupLaw G] {ev : T → G}
variable (m : Marking ev) (δ : ℕ) (hyp : Rips.FourPoint (wordDistance m) δ)

local notation "X" => Boundary (wordDistance m) (1 : G)
local notation "α" => boundaryAction m δ hyp

/-- A closed forward invariant set containing a point other than the
repelling pole contains the attracting pole. -/
theorem attracting_pole_mem_closed_forward_invariant {g : G} {p q : X}
    (live : Function.Injective (fun n : ℤ => g ^ n))
    (along : Shadows m (repr p) (fun n => g ^ n)) (against : Shadows m (repr q) (fun n => g⁻¹ ^ n))
    {W : Set X} (closed : IsClosed W) (forward : MapsTo (α g) W W) {x : X} (hx : x ∈ W) (away : x ≠ q) : p ∈ W := by
  by_contra outside
  let _ : T2Space X := hausdorff_boundary m δ hyp
  obtain ⟨N, arrives⟩ := north_south m δ hyp p q live along against Wᶜ ({x} : Set X)ᶜ
    closed.isOpen_compl outside isClosed_singleton.isOpen_compl (by simpa using away.symm)
  have stays (n : ℕ) : α (g ^ n) x ∈ W := by
    induction n with
    | zero =>
      rw [pow_zero, map_one]
      exact hx
    | succ n ih =>
      rw [pow_succ', map_mul, Homeomorph.mul_apply]
      exact forward ih
  exact arrives N le_rfl x (by simp) (stays N)

/-- The mixed corner inclusion rules out a shifted side that would
send a corner away from the attracting pole. -/
theorem attracting_pole_mem_corner_of_translated_sides {g : G} {p q : X}
    (live : Function.Injective (fun n : ℤ => g ^ n))
    (along : Shadows m (repr p) (fun n => g ^ n)) (against : Shadows m (repr q) (fun n => g⁻¹ ^ n))
    {A L R L' R' : Set X} (closedA : IsClosed A) (closedL : IsClosed L) (cover : L ∪ R = univ)
    (preserves : α g '' A = A) (translates : α g '' L = L')
    (included : A ∩ R ⊆ R') (apart : Disjoint (A ∩ R) (L' ∩ R'))
    {x : X} (hx : x ∈ A ∩ L) (away : x ≠ q) : p ∈ A ∩ L := by
  apply attracting_pole_mem_closed_forward_invariant m δ hyp live along against (closedA.inter closedL) _ hx away
  intro y hy
  have inA : α g y ∈ A := preserves ▸ mem_image_of_mem _ hy.1
  have inL' : α g y ∈ L' := translates ▸ mem_image_of_mem _ hy.2
  have sides : α g y ∈ L ∪ R := cover.symm ▸ mem_univ _
  exact ⟨inA, sides.resolve_right (fun inR =>
    Set.disjoint_left.mp apart ⟨inA, inR⟩ ⟨inL', included ⟨inA, inR⟩⟩)⟩

#print axioms attracting_pole_mem_corner_of_translated_sides

end WellNestedWordProblem.Geometry.RayBoundary

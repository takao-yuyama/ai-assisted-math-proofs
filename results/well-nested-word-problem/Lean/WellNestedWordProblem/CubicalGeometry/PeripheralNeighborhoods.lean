import WellNestedWordProblem.CubicalGeometry.PeripheralTransport

/-! Distinct peripheral cosets have uniformly bounded intersections of
their ordinary neighborhoods. The bound is the supremum of the lengths
of the finite set of transporters between pairs in a finite ball. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup
variable {G T I : Type} [GroupLaw G] {ev : T → G} [Fintype I]

def Near (m : Marking ev) (P : I → Subgroup G) (c : Coset P) (x : G) (R : Nat) :=
  ∃ z : G, representative P c.label z = c ∧ (wordDistance m).d x z ≤ R

noncomputable def ballWindow (m : Marking ev) (P : I → Subgroup G) (R : Nat) : Finset (Coset P) := by
  classical
  exact Finset.univ.biUnion fun i => (MullerSchupp.Treewidth.finiteBall m 1 R).toFinset.image (representative P i)

theorem near_window (m : Marking ev) (P : I → Subgroup G) (c : Coset P) (x : G) (R : Nat)
    (near : Near m P c x R) : x⁻¹ • c ∈ ballWindow m P R := by
  classical
  obtain ⟨z,eq,close⟩ := near
  let y := x⁻¹*z
  have bound : (wordDistance m).d 1 y ≤ R := by
    change m.norm.len (1⁻¹*(x⁻¹*z)) ≤ R
    change m.norm.len (x⁻¹*z) ≤ R at close
    simpa using close
  apply Finset.mem_biUnion.mpr
  refine ⟨c.label,Finset.mem_univ _,Finset.mem_image.mpr ⟨y,List.mem_toFinset.mpr (MullerSchupp.Treewidth.contains_ball m 1 y R bound),?_⟩⟩
  have same := translate_rep P x⁻¹ c.label z 1 (Subgroup.one_mem _)
  simpa [eq,y] using same

theorem bounded_neighborhoods (m : Marking ev) (P : I → Subgroup G)
    (am : ∀ i j (r : G), Infinite (P i ⊓ (P j).map (MulAut.conj r).toMonoidHom : Subgroup G) → i = j ∧ r ∈ P i)
    (R : Nat) : ∃ B : Nat, ∀ (a b : Coset P), a ≠ b → ∀ (x y : G),
      Near m P a x R → Near m P b x R → Near m P a y R → Near m P b y R → (wordDistance m).d x y ≤ B := by
  classical
  let W := ballWindow m P R
  have pool := pair_transporters W (cosets_almost_malnormal P am)
  refine ⟨pool.toFinset.sup m.norm.len,?_⟩
  intro a b ne x y ax bx ay by_
  have mem : x⁻¹*y ∈ pool.toFinset := by
    apply pool.mem_toFinset.mpr
    exact ⟨y⁻¹ • a,near_window m P a y R ay,y⁻¹ • b,near_window m P b y R by_,
      fun eq => ne (MulAction.injective y⁻¹ eq),
      by simpa [mul_smul] using near_window m P a x R ax,
      by simpa [mul_smul] using near_window m P b x R bx⟩
  exact Finset.le_sup (f := m.norm.len) mem

#print axioms bounded_neighborhoods
end WellNestedWordProblem.CubicalGeometry.Depth

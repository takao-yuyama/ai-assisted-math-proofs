import WellNestedWordProblem.CubicalGeometry.FilledUnorientedWalls
import Mathlib.GroupTheory.GroupAction.Quotient

/-! The stabilizer of an oriented filled wall has finite
index in the wall stabilizer. After imposing these subgroups
on finitely many wall orbits, the next filling leaves both
coorientations distinct in every wall orbit. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open MulAction
open scoped Classical
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G : Type} [GroupLaw G] {seeds : List (Set G)} (disc : Discrete seeds) (K : Subgroup G)
variable [K.Normal] (loops : CubicalOrbitLoops seeds disc K)

local notation "Q" => (G⧸K)
local notation "U" => (FilledOrientedWall disc K loops)
local notation "W" => (FilledWall disc K loops)
local notation "Forget" => (unorientedFilledWall disc K loops)
local notation "Other" => (filledWallComplement disc K loops)
local instance instMulActionQuotientSubgroupElemSetFilledOrbitVertexFilledOrientedWall_wNCubeFilledCoorientations : MulAction Q U := filledOrientedWallAction disc K loops
local instance instMulActionQuotientSubgroupFilledWall_wNCubeFilledCoorientations : MulAction Q W := filledWallAction disc K loops

theorem unoriented_filled_wall_moves (g : Q) (u : U) : Forget (g • u)=g • Forget u := rfl

omit [K.Normal] in
theorem filled_wall_complement_ne (u : U) : Other u≠u := by
  obtain ⟨e,reads⟩ := u.property
  have inside : filledGermSource disc K e∈u.val :=
    reads ▸ filled_directed_side_has_source disc K loops e
  intro eq
  have complement : u.valᶜ=u.val := congrArg (fun w : U=>w.val) eq
  have outside : filledGermSource disc K e∈u.valᶜ := complement.symm ▸ inside
  exact outside inside

def filledCoorientationSubgroup (u : U) : Subgroup (MulAction.stabilizer Q (Forget u)) :=
  (MulAction.stabilizer Q u).subgroupOf _

theorem filled_coorientation_subgroup_finite_index (u : U) :
    (filledCoorientationSubgroup disc K loops u).FiniteIndex := by
  let S := MulAction.stabilizer Q (Forget u)
  let _ : MulAction S U := MulAction.compHom U S.subtype
  let F : Finset U := {u,Other u}
  have sub : MulAction.orbit S u⊆↑F := by
    rintro w ⟨g,same⟩
    have hit : g.val • u=w := same
    have eq : Forget w=Forget u := by
      rw [←hit,unoriented_filled_wall_moves]
      exact g.property
    have rel : w=u ∨ w=Other u := Quotient.exact eq
    simpa only [F,Finset.coe_insert,Set.mem_insert_iff,Finset.coe_singleton,Set.mem_singleton_iff] using rel
  let _ : Finite (MulAction.orbit S u) := (F.finite_toSet.subset sub).to_subtype
  have finite : Finite (S ⧸ MulAction.stabilizer S u) :=
    Finite.of_equiv _ (MulAction.orbitEquivQuotientStabilizer S u)
  have same : MulAction.stabilizer S u=filledCoorientationSubgroup disc K loops u := rfl
  rw [←same]
  exact Subgroup.finiteIndex_iff_finite_quotient.mpr finite

theorem filled_wall_kernel_preserves_coorientations
    {A I : Type} [Group A] (π : Q→*A) (p : I→U)
    (cover : ∀ w : W,∃ i : I,∃ g : Q,g • w=Forget (p i))
    (deep : ∀ i,π.ker.comap (MulAction.stabilizer Q (Forget (p i))).subtype≤
      filledCoorientationSubgroup disc K loops (p i))
    (k : Q) (killed : k∈π.ker) (u : U) (fix : k • Forget u=Forget u) : k • u=u := by
  obtain ⟨i,g,align⟩ := cover (Forget u)
  let h := g*k*g⁻¹
  have move (x : W) : h • (g • x)=g • (k • x) := by simp [h,←mul_smul,mul_assoc]
  have hFix : h • Forget (p i)=Forget (p i) := by rw [←align,move,fix]
  have hKilled : π h=1 := by
    change π k=1 at killed
    simp [h,killed]
  have preserves : h • p i=p i := deep i (show (⟨h,hFix⟩ : MulAction.stabilizer Q (Forget (p i)))∈
    π.ker.comap (MulAction.stabilizer Q (Forget (p i))).subtype from hKilled)
  have related : g • u=p i ∨ g • u=Other (p i) :=
    Quotient.exact ((unoriented_filled_wall_moves disc K loops g u).trans align)
  have atU : h • (g • u)=g • u := by
    rcases related with eq|flip
    · rwa [eq]
    · rw [flip,←filled_wall_complement_moves,preserves]
  apply MulAction.injective g
  simpa [h,←mul_smul,mul_assoc] using atU

theorem filled_kernel_coorientations_are_distinct
    {A : Type} [Group A] (π : Q→*A)
    (preserves : ∀ k∈π.ker,∀ u : U,k • Forget u=Forget u → k • u=u) (u : U) :
    (⟦u⟧ : Quotient (orbitRel π.ker U))≠⟦Other u⟧ := by
  intro eq
  obtain ⟨k,related⟩ := Quotient.exact eq
  have causes : k.val • Other u=u := related
  have sameWall : Forget (Other u)=Forget u := Quotient.sound (Or.inr rfl)
  have fixes : k.val • Forget (Other u)=Forget (Other u) := by
    rw [←unoriented_filled_wall_moves,causes,sameWall]
  exact filled_wall_complement_ne disc K loops u ((preserves k.val k.property (Other u) fixes).symm.trans causes)

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_coorientation_subgroup_finite_index
#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_kernel_coorientations_are_distinct

import WellNestedWordProblem.MalnormalSpecialQuotients.LocalPathUniqueness
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotLiftedChamberPaths

/-! In a local cubical model the actual cube at a given initial
corner with prescribed positive axes is unique. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.Development
noncomputable section

variable {L V : Type} {E : L → L → Prop} {X : Local E V}
local instance instDecidableEqHyperplane_wNMSQTDoubleDotCubeUniqueness : DecidableEq (Hyperplane X) := Classical.decEq _

private theorem cube_eq_of_data {A B : Cube X} (axis : A.axes = B.axes)
    (phase : A.sheet = B.sheet) (point : A.point = B.point) : A = B := by
  rcases A with ⟨axes₁,sheet₁,point₁,support₁,edges₁,comm₁⟩
  rcases B with ⟨axes₂,sheet₂,point₂,support₂,edges₂,comm₂⟩
  change axes₁ = axes₂ at axis
  change sheet₁ = sheet₂ at phase
  change point₁ = point₂ at point
  subst axes₂
  subst sheet₂
  subst point₂
  rfl

/-- Two cubes with the same positive directions and initial corner
have the same points, obtained by following the indicated subwords. -/
theorem eq_of_axes_initial {A B : Cube X} (axis : A.axes = B.axes)
    (initial : A.corner ∅ = B.corner ∅) : A = B := by
  have sheet : A.sheet = B.sheet := by
    simpa only [Cube.corner,bits_empty,add_zero] using congrArg Prod.snd initial
  apply cube_eq_of_data axis sheet
  funext s
  let offset := s ∩ A.axes
  have in_A : offset ⊆ A.axes := Finset.inter_subset_right
  have in_B : offset ⊆ B.axes := in_A.trans_eq axis
  have same_word : A.product offset in_A = B.product offset in_B := rfl
  have at_B : Path (cover X) (A.corner ∅) (A.product offset in_A) (B.corner offset) :=
    initial.symm ▸ same_word.symm ▸ B.in_cube offset in_B
  have eq := path_end_unique (cover X) (A.in_cube offset in_A) at_B
  have eq_points : A.point offset = B.point offset := congrArg (fun s : Sheets X => s.1) eq
  have lhs := A.support s
  have rhs : B.point offset = B.point s := by simpa only [offset,axis] using B.support s
  exact lhs.symm.trans (eq_points.trans rhs)

variable [Finite L] [Finite V]

/-- A developed cube is unique at its coordinate once its positive
axes are fixed. -/
theorem lifted_cube_eq_of_axes_coordinate (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
    {base : Sheets X} (u v : FaceCover.Site (Foot base)) (axis : u.face.axes = v.face.axes)
    (read : coordinate u = coordinate v) : u = v := by
  have start : u.face.corner ∅ = v.face.corner ∅ :=
    path_end_unique (cover X) (coordinate_path u) (read.symm ▸ coordinate_path v)
  exact lift_eq_of_face_coordinate sy ir (eq_of_axes_initial axis start) read

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube.lifted_cube_eq_of_axes_coordinate

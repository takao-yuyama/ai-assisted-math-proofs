import WellNestedWordProblem.MalnormalSpecialQuotients.FreeCarrierOrbitCoordinates
import WellNestedWordProblem.CubicalGeometry.FilledWordMarking
import WNPlaneCyclic

/-! A finite-index subgroup has equivariant coordinates on
the ambient group, exact on the subgroup. The coordinate
fibres are finite and adjacent points have bounded steps. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G A B : Type} [GroupLaw G] {ev : A→G}
variable (P : Subgroup G)

@[instance_reducible] def finiteIndexLeftAction : MulAction P G where
  smul g x := g.val*x
  one_smul x := one_mul x
  mul_smul g h x := mul_assoc g.val h.val x

theorem finite_index_left_action_has_finite_orbits [P.FiniteIndex] :
    letI := finiteIndexLeftAction P
    Finite (Orbit P G) := by
  let _ := finiteIndexLeftAction P
  let map (q : G⧸P) : Orbit P G := point P q.out⁻¹
  apply Finite.of_surjective map
  intro q
  obtain ⟨x,rfl⟩ := Quotient.mk_surjective q
  let z : G⧸P := QuotientGroup.mk x⁻¹
  have eq : (QuotientGroup.mk z.out : G⧸P)=QuotientGroup.mk x⁻¹ := Quotient.out_eq z
  have live : x*z.out∈P := by
    have inside := P.inv_mem (QuotientGroup.eq.mp eq)
    rwa [mul_inv_rev,inv_inv,inv_inv] at inside
  let h : P := ⟨x*z.out,live⟩
  have read : h • z.out⁻¹=x := by
    change (x*z.out)*z.out⁻¹=x
    exact mul_inv_cancel_right ..
  exact ⟨z,(orbit_move h z.out⁻¹).symm.trans (congrArg (point P) read)⟩

theorem finite_index_word_coordinates [P.FiniteIndex] (m : Marking ev)
    {gen : B→P} (n : letI := WNPlane.projectLaw P; Marking gen) :
    letI := WNPlane.projectLaw P
    letI := finiteIndexLeftAction P
    Nonempty (CarrierOrbitCoordinates (wordDistance n) (wordDistance m) (1 : G)) := by
  classical
  let _ := WNPlane.projectLaw P
  let _ := finiteIndexLeftAction P
  let _ := finite_index_left_action_has_finite_orbits P
  have iso (h : P) (x y : G) :
      (wordDistance m).d (h • x) (h • y)=(wordDistance m).d x y :=
    MullerSchupp.CenterGeometry.dist_translate m.norm h.val x y
  have free (h : P) (x : G) (eq : h • x=x) : h=1 := by
    apply Subtype.ext
    change h.val=1
    exact mul_right_cancel (eq.trans (one_mul x).symm)
  have proper (R : ℕ) : {h : P | (wordDistance m).d 1 (h • 1)≤R}.Finite := by
    apply ((MullerSchupp.Treewidth.finiteBall m 1 R).toFinset.finite_toSet.preimage
      (show Function.Injective (Subtype.val : P→G) from Subtype.val_injective).injOn).subset
    intro h small
    change (wordDistance m).d 1 (h.val*1)≤R at small
    rw [mul_one] at small
    exact List.mem_toFinset.mpr (MullerSchupp.Treewidth.contains_ball m 1 h.val R small)
  exact carrier_orbit_coordinates_exist (wordDistance n) (wordDistance m) 1 free iso
    (MullerSchupp.CenterGeometry.dist_translate n.norm) proper

theorem finite_preimage_under_finite_index_word_coordinates (m : Marking ev)
    {gen : B→P} (n : letI := WNPlane.projectLaw P; Marking gen)
    (coordinates : letI := WNPlane.projectLaw P
      letI := finiteIndexLeftAction P
      CarrierOrbitCoordinates (wordDistance n) (wordDistance m) (1 : G))
    {S : Set P} (finite : S.Finite) : (coordinates.read ⁻¹' S).Finite := by
  classical
  let _ := finiteIndexLeftAction P
  let D := wordDistance m
  have bound (h : P) : {x : G | D.d h.val x≤coordinates.offset}.Finite := by
    apply (MullerSchupp.Treewidth.finiteBall m h.val coordinates.offset).toFinset.finite_toSet.subset
    exact fun x hx=>List.mem_toFinset.mpr (MullerSchupp.Treewidth.contains_ball m h.val x coordinates.offset hx)
  have all : (⋃ h∈S,{x : G | D.d h.val x≤coordinates.offset}).Finite := finite.biUnion (fun h _=>bound h)
  apply all.subset
  intro x hx
  have d := coordinates.close x
  change D.d x ((coordinates.read x).val*1)≤coordinates.offset at d
  rw [mul_one,D.symm] at d
  exact Set.mem_iUnion₂.mpr ⟨coordinates.read x,hx,d⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.finite_index_word_coordinates
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.finite_preimage_under_finite_index_word_coordinates

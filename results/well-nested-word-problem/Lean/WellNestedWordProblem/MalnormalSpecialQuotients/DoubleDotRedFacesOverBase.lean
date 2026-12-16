import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotLiftedRedFaces
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotRedCubeUniqueness
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotRedElevationConnectivity

/-! A red cube contains a red face over every face of its black
projection. The developed red elevation therefore reflects the
corresponding lifted face relations. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.RedCube

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical
noncomputable section

variable {L V : Type} {E : L → L → Prop} {X : Local E V} {Q : Peripheral X}
local instance instDecidableEqHyperplane_wNMSQTDoubleDotRedFacesOverBase : DecidableEq (Hyperplane X) := Classical.decEq _

/-- Restrict a red cube to any specified face of its base cube. -/
theorem face_over_base (B : RedCube Q) (A : Cube X) (face : Cube.Face A B.base) :
    ∃ R : RedCube Q, R.base = A ∧ Face R B := by
  obtain ⟨offset,within,apart,subset,corner⟩ := face
  let point (s : Finset (Hyperplane X)) := B.point (offset ∪ (s ∩ A.axes))
  have at_trim (s : Finset (Hyperplane X)) (inside : s ⊆ A.axes) :
      point s = B.point (offset ∪ s) := by simp only [point,Finset.inter_eq_left.mpr inside]
  let R : RedCube Q := by
    refine ⟨A,point,?_,?_,?_⟩
    · intro s
      exact at_trim _ Finset.inter_subset_right
    · intro s
      exact (B.projects _).trans
        ((congrArg Prod.fst (corner (s ∩ A.axes) Finset.inter_subset_right)).symm.trans (A.support s))
    · intro s hs h ha off
      have inserts : insert h s ⊆ A.axes := Finset.insert_subset_iff.mpr ⟨ha,hs⟩
      rw [at_trim s hs,at_trim _ inserts]
      have eq : offset ∪ insert h s = insert h (offset ∪ s) := by
        ext j
        simp only [Finset.mem_union,Finset.mem_insert]
        tauto
      rw [eq]
      apply B.edges
      · exact Finset.union_subset within (hs.trans subset)
      · exact subset ha
      · exact fun hit => (Finset.mem_union.mp hit).elim (fun hmem => Finset.disjoint_left.mp apart hmem ha) off
  refine ⟨R,rfl,offset,within,apart,subset,?_⟩
  intro s hs
  exact Prod.ext (at_trim s hs) (congrArg (fun q : Sheets X => q.2) (corner s hs))

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.RedCube

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.CubicalGeometry.Depth
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup
noncomputable section

variable {G L V I : Type} [GroupLaw G] [Fintype L] [Finite V]
variable {E : L → L → Prop} {X : Local E V} {o : V}
variable (e : G ≃* loops X o) (P : I → Subgroup G) (Z : I → Peripheral X) (p : PeripheralFrame X o Z)
variable [∀ i,Finite (Z i).W]

/-- Within one developed peripheral elevation every face
relation between the black projections lifts to a red relation. -/
theorem red_projection_reflects_le (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
    (c : Coset P) (u v : RedElevation e P Z p c)
    (below : blackProjection Z (o,0) u.val ≤ blackProjection Z (o,0) v.val) : u.val ≤ v.val := by
  obtain ⟨A,a_face,a_tag⟩ := u.property
  obtain ⟨B,b_face,b_tag⟩ := v.property
  have projection_u : (blackProjection Z (o,0) u.val).face = A.base := congrArg (project Z) a_face
  have projection_v : (blackProjection Z (o,0) v.val).face = B.base := congrArg (project Z) b_face
  have face : Cube.Face A.base B.base := by
    have face := below.choose
    rwa [projection_u,projection_v] at face
  obtain ⟨R,base,sub⟩ := RedCube.face_over_base B A.base face
  obtain ⟨w,w_face,w_le,w_coord,w_tag⟩ := (red_face_lift e P Z p sy ir c R B v.val b_face b_tag sub).exists
  have w_shadow : (blackProjection Z (o,0) w).face = R.base := congrArg (project Z) w_face
  obtain ⟨projected,u_coord⟩ := (Cube.le_iff_coordinates sy ir _ _).mp below
  have reading : Cube.word (Cube.incidence projected) = Cube.word (Cube.incidence sub.base) := by
    have eq₁ : A.base.corner ∅ = B.base.corner (Cube.offset projected) :=
      (congrArg (fun C : Cube X => C.corner ∅) projection_u).symm.trans
        ((Cube.corner_offset projected).trans
          (congrArg (fun C : Cube X => C.corner (Cube.offset projected)) projection_v))
    have eq₂ : A.base.corner ∅ = B.base.corner (Cube.offset sub.base) :=
      (congrArg (fun C : Cube X => C.corner ∅) base).symm.trans (Cube.corner_offset sub.base)
    have same := B.base.sheet_injective (congrArg Prod.snd (eq₁.symm.trans eq₂))
    simp only [Cube.word_face,Cube.product]
    exact Finset.noncommProd_congr same (fun _ _ => rfl) _
  have pos : Cube.coordinate (blackProjection Z (o,0) u.val) = Cube.coordinate (blackProjection Z (o,0) w) := by
    change siteCoordinate Z (o,0) u.val = siteCoordinate Z (o,0) w
    rw [w_coord,←reading]
    change siteCoordinate Z (o,0) v.val =
      siteCoordinate Z (o,0) u.val * (Cube.word (Cube.incidence projected))⁻¹ at u_coord
    rw [u_coord,inv_mul_cancel_right]
  have same_shadow := Cube.lift_eq_of_face_coordinate sy ir (projection_u.trans (base.symm.trans w_shadow.symm)) pos
  have same := red_site_eq_of_elevation e P Z p sy ir c A R u.val w a_face w_face same_shadow a_tag w_tag
  exact same.symm ▸ w_le

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.red_projection_reflects_le

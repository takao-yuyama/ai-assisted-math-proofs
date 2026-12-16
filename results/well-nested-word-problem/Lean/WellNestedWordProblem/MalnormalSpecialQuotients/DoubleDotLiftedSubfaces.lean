import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotCubeUniqueness
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotCutFaces

/-! Explicit lifted subfaces and their Artin coordinates. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover
noncomputable section

variable {L V : Type} {E : L → L → Prop} {X : Local E V} {base : Sheets X}
local instance instDecidableEqHyperplane_wNMSQTDoubleDotLiftedSubfaces : DecidableEq (Hyperplane X) := Classical.decEq _

/-- Take the specified subface at the indicated corner of a lifted cube. -/
def liftedFaceAt (u : Site (Foot base)) {free fixed : Finset (Hyperplane X)}
    (sub : free ⊆ u.face.axes) (bound : fixed ⊆ u.face.axes) (apart : Disjoint fixed free) :
    Site (Foot base) :=
  ⟨faceAt u.face free fixed sub bound apart,
    u.route ≫ Groupoid.inv (incidence (faceAt_face u.face sub bound apart))⟩

theorem lifted_face_at_le (u : Site (Foot base)) {free fixed : Finset (Hyperplane X)}
    (sub : free ⊆ u.face.axes) (bound : fixed ⊆ u.face.axes) (apart : Disjoint fixed free) :
    liftedFaceAt u sub bound apart ≤ u := by
  refine ⟨faceAt_face u.face sub bound apart,?_⟩
  change (u.route ≫ Groupoid.inv (incidence (faceAt_face u.face sub bound apart))) ≫
    incidence (faceAt_face u.face sub bound apart) = u.route
  rw [Category.assoc,Groupoid.inv_comp,Category.comp_id]

theorem face_at_initial (C : Cube X) {free fixed : Finset (Hyperplane X)} (sub : free ⊆ C.axes)
    (bound : fixed ⊆ C.axes) (apart : Disjoint fixed free) :
    (faceAt C free fixed sub bound apart).corner ∅ = C.corner fixed := by
  simpa only [Finset.union_empty] using corner_faceAt C sub bound apart (Finset.empty_subset _)

theorem lifted_face_at_coordinate (u : Site (Foot base)) {free fixed : Finset (Hyperplane X)}
    (sub : free ⊆ u.face.axes) (bound : fixed ⊆ u.face.axes) (apart : Disjoint fixed free) :
    coordinate (liftedFaceAt u sub bound apart) = coordinate u * u.face.product fixed bound := by
  let f := faceAt_face u.face sub bound apart
  have position : offset f = fixed := unique_offset f (face_at_initial u.face sub bound apart)
  change (word (u.route ≫ Groupoid.inv (incidence f)))⁻¹ = _
  rw [word_comp,word_inv,mul_inv_rev,inv_inv,word_face]
  exact congrArg (fun z => coordinate u * z) (Finset.noncommProd_congr position (fun _ _ => rfl) _)

variable {D : Finset (Hyperplane X)} {t : Mask X}

/-- Every lifted subface retains the fixed parity of a flat piece. -/
def flatFaceAt (u : FlatSite base D t) {free fixed : Finset (Hyperplane X)}
    (sub : free ⊆ u.val.face.axes) (bound : fixed ⊆ u.val.face.axes)
    (apart : Disjoint fixed free) : FlatSite base D t := by
  refine ⟨liftedFaceAt u.val sub bound apart,u.property.1.mono_left sub,?_⟩
  intro j hj
  have no : j ∉ fixed := fun h => Finset.disjoint_left.mp u.property.1 (bound h) hj
  change (u.val.face.corner fixed).2 j = t j
  simp only [Cube.corner,Pi.add_apply,bits,no,ite_false,add_zero]
  exact u.property.2 j hj

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube


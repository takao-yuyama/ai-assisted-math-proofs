import WellNestedWordProblem.MalnormalSpecialQuotients.FaceLoopEquivalence
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotCutAction

/-! The universal face cover of the double-dot model has actual Artin
coordinates. They determine a lifted face and turn the deck action
into ordinary left multiplication. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover
noncomputable section

variable {L V : Type} {E : L → L → Prop} {X : Local E V}
local instance instDecidableEqHyperplane_wNMSQTDoubleDotFaceDevelopment : DecidableEq (Hyperplane X) := Classical.decEq _

/-- The directed Artin displacement from the chosen foot to the
initial corner of the lifted cube. -/
def coordinate {o : Sheets X} (v : Site (Foot o)) : Artin E :=
  (word v.route)⁻¹

theorem coordinate_path {o : Sheets X} (v : Site (Foot o)) :
    Path (cover X) o (coordinate v) (v.face.corner ∅) := by
  have h := (realized v.route).reverse
  change Path (cover X) ((vertex o).corner ∅) (coordinate v) (v.face.corner ∅) at h
  simpa only [vertex_corner] using h

theorem word_injective_from_foot [Finite L] [Finite V]
    (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a) (o : Sheets X) {y : FreeGroupoid (Cube X)} :
    Function.Injective (fun p : Foot o ⟶ y => word p) := by
  intro p q h
  change word p = word q at h
  let loop : End (Foot o) := p ≫ Groupoid.inv q
  have one : labelMap o loop = 1 := by
    apply Subtype.ext
    change word (p ≫ Groupoid.inv q) = 1
    rw [word_comp,word_inv,h,inv_mul_cancel]
  have trivial : loop = 1 := labelMap_injective sy ir o (one.trans (map_one _).symm)
  calc
    p = loop ≫ q := by simp [loop,Groupoid.inv_eq_inv]
    _ = q := by rw [trivial,End.one_def,Category.id_comp]

/-- Initial coordinates and physical cubes describe all points of the
universal face cover. The coordinate alone suffices over a fixed cube. -/
theorem site_for_coordinate {o : Sheets X} (C : Cube X) {g : Artin E}
    (p : Path (cover X) o g (C.corner ∅)) :
    ∃ v : Site (Foot o), v.face = C ∧ coordinate v = g := by
  obtain ⟨a,read⟩ := all_labels p
  let attaches := C.vertex_face (s := ∅) (Finset.empty_subset _)
  let enter := incidence attaches
  have base : word enter = 1 := by
    change word (incidence attaches) = (1 : Artin E)
    have eq := unique_offset attaches (vertex_corner (C.corner ∅))
    rw [word_face]
    simpa only [eq] using C.product_empty
  refine ⟨⟨C,Groupoid.inv a ≫ enter⟩,rfl,?_⟩
  change (word (Groupoid.inv a ≫ enter))⁻¹ = g
  rw [word_comp,word_inv,read,base,one_mul,inv_inv]

/-- A geometric face inclusion lifts when its Artin displacements
agree. This identifies the lifted face relation itself. -/
theorem le_iff_coordinates [Finite L] [Finite V]
    (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
    {o : Sheets X} (u v : Site (Foot o)) :
    u ≤ v ↔ ∃ f : Face u.face v.face,
      coordinate v = coordinate u * (word (incidence f))⁻¹ := by
  constructor
  · rintro ⟨f,r⟩
    refine ⟨f,?_⟩
    change u.route ≫ incidence f = v.route at r
    simp only [coordinate,←r,word_comp,mul_inv_rev]
  · rintro ⟨f,h⟩
    refine ⟨f,?_⟩
    change u.route ≫ incidence f = v.route
    apply word_injective_from_foot sy ir o
    apply inv_injective
    simpa only [coordinate,word_comp,mul_inv_rev] using h.symm

theorem deck_coordinate {o : Sheets X} (g : End (Foot o)) (v : Site (Foot o)) :
    coordinate (deck (Foot o) g v) = word g * coordinate v := by
  change (word (CategoryTheory.inv g ≫ v.route))⁻¹ = _
  rw [←Groupoid.inv_eq_inv,word_comp,word_inv,mul_inv_rev,inv_inv]
  rfl

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube.site_for_coordinate
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube.le_iff_coordinates

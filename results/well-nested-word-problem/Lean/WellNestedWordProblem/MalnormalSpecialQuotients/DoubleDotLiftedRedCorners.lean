import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotMixedContactRecognition

/-! Every corner of a red cell lifts in the same peripheral
elevation, with the reading given by the intervening cube axes. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.CubicalGeometry.Depth
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup
noncomputable section

variable {G L V I : Type} [GroupLaw G] [Fintype L] [Finite V]
variable {E : L → L → Prop} {X : Local E V} {o : V}
variable (e : G ≃* loops X o) (P : I → Subgroup G) (Z : I → Peripheral X) (p : PeripheralFrame X o Z)
variable [∀ i,Finite (Z i).W]
local instance instDecidableEqHyperplane_wNMSQTDoubleDotLiftedRedCorners : DecidableEq (Hyperplane X) := Classical.decEq _

/-- The designated corner has a lifted red vertex face and stays
in the same peripheral coset as the lifted cube. -/
theorem red_corner_lift (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
    (c : Coset P) (R : RedCube (Z c.label)) (u : AugmentedSite Z (o,0))
    (shape : u.face = originalRed Z c.label R)
    (tag : Cube.AtPeripheralOrigin e P Z p c R (siteCoordinate Z (o,0) u))
    (s : Finset (Hyperplane X)) (sub : s ⊆ R.base.axes) :
    ∃ v : AugmentedSite Z (o,0),
      v.face = originalRed Z c.label (RedCube.vertex (R.corner s)) ∧
        v ≤ u ∧ siteCoordinate Z (o,0) v = siteCoordinate Z (o,0) u * R.base.product s sub ∧
        Cube.AtPeripheralOrigin e P Z p c (RedCube.vertex (R.corner s)) (siteCoordinate Z (o,0) v) := by
  let A := RedCube.vertex (R.corner s)
  let f : RedCube.Face A R := R.vertex_face sub
  have projected : A.base = Cube.vertex (R.base.corner s) :=
    congrArg Cube.vertex (Prod.ext (R.projects s) rfl)
  have source : A.base.corner ∅ = R.base.corner s :=
    (congrArg (fun C : Cube X => C.corner ∅) projected).trans (Cube.vertex_corner _)
  have shadow : (blackProjection Z (o,0) u).face = R.base := congrArg (project Z) shape
  have start : Path (cover X) (o,0) (siteCoordinate Z (o,0) u) (R.base.corner ∅) :=
    (congrArg (fun C : Cube X => C.corner ∅) shadow) ▸ Cube.coordinate_path (blackProjection Z (o,0) u)
  have step : Path (cover X) (o,0) (siteCoordinate Z (o,0) u * R.base.product s sub) (A.base.corner ∅) :=
    source.symm ▸ start.append (R.base.in_cube s sub)
  obtain ⟨b,base,loc⟩ := Cube.site_for_coordinate A.base step
  obtain ⟨v,v_face,v_proj⟩ := augmented_site_of_projection Z (o,0) (originalRed Z c.label A) b base.symm
  have coord : siteCoordinate Z (o,0) v = siteCoordinate Z (o,0) u * R.base.product s sub := by
    change Cube.coordinate (blackProjection Z (o,0) v) = _
    rw [v_proj,loc]
  have at_s : Cube.word (Cube.incidence f.base) = R.base.product s sub := by
    simp only [Cube.word_face,Cube.unique_offset f.base source]
  have face : v.face ≤ u.face := by
    rw [v_face,shape]
    exact Cell.Face.red c.label f
  have related : v ≤ u := by
    apply (augmented_le_iff_coordinates Z (o,0) sy ir v u).mpr
    refine ⟨face,?_⟩
    rw [projected_red_read Z v_face shape face f,at_s,coord,mul_inv_cancel_right]
  exact ⟨v,v_face,related,coord,(red_elevation_of_le e P Z p sy ir c v u v_face shape related).mpr tag⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.red_corner_lift

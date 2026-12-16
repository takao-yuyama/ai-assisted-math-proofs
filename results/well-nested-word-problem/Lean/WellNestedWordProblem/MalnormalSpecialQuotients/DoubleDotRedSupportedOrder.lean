import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotRedFacesOverBase
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotRedSupportedCubes

/-! The developed red face order is the order of the lifted
black cubes whose corners stay in that peripheral support. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.CubicalGeometry.Depth
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup
noncomputable section

variable {G L V I : Type} [GroupLaw G] [Fintype L] [Finite V]
variable {E : L → L → Prop} {X : Local E V} {o : V}
variable (e : G ≃* loops X o) (P : I → Subgroup G) (Z : I → Peripheral X) (p : PeripheralFrame X o Z)
variable [∀ i,Finite (Z i).W]

/-- Cubes all of whose developed corners lie in a specified set. -/
abbrev SupportedCubes (S : Set (Artin E)) (o : Sheets X) :=
  {v : Site (Cube.Foot o) // ∀ (s : Finset (Hyperplane X)) (hs : s ⊆ v.face.axes),
    Cube.coordinate v * v.face.product s hs ∈ S}

abbrev RedSupportedCubes (c : Coset P) :=
  SupportedCubes (X := X) (Cube.peripheralCoordinates o e P Z p c) (o,0)

/-- All corners of the projection of a lifted red cube belong
to the same developed peripheral support. -/
def redToSupported (c : Coset P) (u : RedElevation e P Z p c) : RedSupportedCubes e P Z p c := by
  let C := blackProjection Z (o,0) u.val
  refine ⟨C,?_⟩
  intro s hs
  obtain ⟨R,face,tag⟩ := u.property
  have axes : C.face.axes = R.base.axes := congrArg (fun f : Stage Z ∅ 0 => (project Z f).axes) face
  have in_R : s ⊆ R.base.axes := fun g h => axes ▸ hs h
  have read : C.face.product s hs = R.base.product s in_R := rfl
  have path : Path (cover X) (o,0) (Cube.coordinate C * C.face.product s hs) (C.face.corner s) :=
    (Cube.coordinate_path C).append (C.face.in_cube s hs)
  let x : sites X o :=
    ⟨Cube.coordinate C * C.face.product s hs,(C.face.corner s).1,DoubleDot.forget X path⟩
  have loc : x ∈ peripheralSupport X o e P Z p c :=
    red_corner_in_support e P Z p c R tag s in_R x (congrArg (Cube.coordinate C * ·) read)
  exact ⟨x,loc,rfl⟩

omit [Fintype L] in
/-- A supported black cube is the projection of an actual red lift. -/
theorem supported_has_red_lift (c : Coset P)
    (v : RedSupportedCubes e P Z p c) :
    ∃ u : RedElevation e P Z p c, blackProjection Z (o,0) u.val = v.val := by
  obtain ⟨R,base,tag⟩ := Cube.red_cube_of_supported_corners e P Z p c v.val v.property
  obtain ⟨u,shape,shadow⟩ := augmented_site_of_projection Z (o,0) (originalRed Z c.label R) v.val base
  have read : siteCoordinate Z (o,0) u = Cube.coordinate v.val := congrArg Cube.coordinate shadow
  exact ⟨⟨u,R,shape,read.symm ▸ tag⟩,shadow⟩

instance redElevationPreorder (c : Coset P) : Preorder (RedElevation e P Z p c) := by
  unfold RedElevation
  infer_instance

/-- The full order of the red elevation has the concrete
description by supported cubes in the developed black complex. -/
def redSupportedOrderIso (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
    (c : Coset P) :
    RedElevation e P Z p c ≃o RedSupportedCubes e P Z p c where
  toFun := redToSupported e P Z p c
  invFun v := (supported_has_red_lift e P Z p c v).choose
  left_inv u := by
    obtain ⟨R,face,tag⟩ := u.property
    let v := (supported_has_red_lift e P Z p c (redToSupported e P Z p c u)).choose
    obtain ⟨S,shape,label⟩ := v.property
    have same : blackProjection Z (o,0) v.val = blackProjection Z (o,0) u.val :=
      (supported_has_red_lift e P Z p c (redToSupported e P Z p c u)).choose_spec
    apply Subtype.ext
    exact red_site_eq_of_elevation e P Z p sy ir c S R v.val u.val shape face same label tag
  right_inv v := Subtype.ext (supported_has_red_lift e P Z p c v).choose_spec
  map_rel_iff' := by
    intro u v
    change blackProjection Z (o,0) u.val ≤ blackProjection Z (o,0) v.val ↔ u.val ≤ v.val
    exact ⟨red_projection_reflects_le e P Z p sy ir c u v,fun h => projection_monotone Z (o,0) h⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.redSupportedOrderIso

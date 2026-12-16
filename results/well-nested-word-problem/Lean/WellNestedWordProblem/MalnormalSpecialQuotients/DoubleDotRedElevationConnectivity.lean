import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotRedAnchors
import WellNestedWordProblem.MalnormalSpecialQuotients.LocalIncidencePaths

/-! All lifted red cubes in a fixed peripheral elevation are
connected by actual red face incidences. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.CubicalGeometry.Depth
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup
noncomputable section

variable {G L V I : Type} [GroupLaw G] [Fintype L] [Finite V]
variable {E : L → L → Prop} {X : Local E V} {o : V}
variable (e : G ≃* loops X o) (P : I → Subgroup G) (Z : I → Peripheral X) (p : PeripheralFrame X o Z)
variable [∀ i,Finite (Z i).W]

/-- The actual lifted red faces in one specified peripheral coset. -/
def RedElevation (c : Coset P) :=
  {v : AugmentedSite Z (o,0) // ∃ R : RedCube (Z c.label),
    v.face = originalRed Z c.label R ∧ Cube.AtPeripheralOrigin e P Z p c R (siteCoordinate Z (o,0) v)}

omit [Fintype L] [∀ i,Finite (Z i).W] in
theorem peripheral_vertex_in_elevation {c : Coset P} {x : sites X o} {u : AugmentedSite Z (o,0)}
    (anchor : IsPeripheralVertex e P Z p c x u) :
    ∃ R : RedCube (Z c.label),
      u.face = originalRed Z c.label R ∧ Cube.AtPeripheralOrigin e P Z p c R (siteCoordinate Z (o,0) u) := by
  obtain ⟨q,face,read,loc⟩ := anchor
  exact ⟨RedCube.vertex (q,CutLocal.sheet X o x),face,read.symm ▸ loc⟩

/-- Two red faces in the same elevation have a path through
canonical red vertices and actual red edges. -/
theorem red_elevation_connected (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
    (c : Coset P) (u v : RedElevation e P Z p c) :
    Relation.EqvGen (fun x y : RedElevation e P Z p c => x.val ≤ y.val) u v := by
  classical
  let S := Cube.peripheralCoordinates o e P Z p c
  let phys (x : S) : sites X o := x.property.choose
  have coordinate (x : S) : (phys x).val = x.val := x.property.choose_spec.2
  have inside (x : S) : phys x ∈ peripheralSupport X o e P Z p c := x.property.choose_spec.1
  have vertex (x : S) : ∃! z : AugmentedSite Z (o,0), IsPeripheralVertex e P Z p c (phys x) z :=
    peripheral_vertex e P Z p sy ir c (phys x) (inside x)
  let pick (x : S) : RedElevation e P Z p c :=
    ⟨(vertex x).choose,peripheral_vertex_in_elevation e P Z p (vertex x).choose_spec.1⟩
  have is_pick (x : S) : IsPeripheralVertex e P Z p c (phys x) (pick x).val := (vertex x).choose_spec.1
  let Y := ArtinHull.local_ S (Cube.peripheral_coordinates_convex o e P Z p c) ir
  let rel (x y : RedElevation e P Z p c) := x.val ≤ y.val
  have edge (k : L) {x y : S} (step : Y.edge k x y) : Relation.EqvGen rel (pick x) (pick y) := by
    have read : (phys y).val = (phys x).val*gen E k := by rw [coordinate,coordinate]; exact step
    obtain ⟨R,w,face,tag,at_w,left,right⟩ :=
      peripheral_vertex_edge e P Z p sy ir c (phys x) (phys y) k read
        (pick x).val (pick y).val (is_pick x) (is_pick y)
    let mid : RedElevation e P Z p c := ⟨w,R,face,at_w.symm ▸ tag⟩
    exact .trans _ mid _ (.rel _ _ left) (.symm _ _ (.rel _ _ right))
  have anchored (f : RedElevation e P Z p c) : ∃ x : S, (pick x).val ≤ f.val := by
    obtain ⟨R,face,tag⟩ := f.property
    obtain ⟨z,z_at,z_le⟩ := red_anchor_below e P Z p sy ir c R f.val face tag
    let x₀ := augmentedOrigin Z f.val
    have red : x₀ ∈ peripheralSupport X o e P Z p c := by
      obtain ⟨v,_,read⟩ := tag
      exact ⟨v,read⟩
    let x : S := ⟨x₀.val,⟨x₀,red,rfl⟩⟩
    have same : phys x = x₀ := Subtype.ext (coordinate x)
    have matching : z = (pick x).val := (vertex x).choose_spec.2 z (same.symm ▸ z_at)
    exact ⟨x,matching ▸ z_le⟩
  obtain ⟨x,left⟩ := anchored u
  obtain ⟨y,right⟩ := anchored v
  obtain ⟨_,walk⟩ := ArtinHull.connected S (Cube.peripheral_coordinates_convex o e P Z p c) ir x y
  exact .trans _ _ _ (.symm _ _ (.rel _ _ left))
    (.trans _ _ _ (lifts_incidence_path Y pick rel edge walk) (.rel _ _ right))

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.red_elevation_connected

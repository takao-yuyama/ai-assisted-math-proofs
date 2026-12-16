import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotMixedContactRecognition
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotRedCubeUniqueness
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotCubeUniqueness

/-! Red lifts over wall vertices have actual face relations whenever
their black projections lie on the indicated red cube. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical
noncomputable section

variable {L V : Type} {E : L → L → Prop} {X : Local E V} [Fintype L] [Finite V]
variable {o : V} {D : Finset (Hyperplane X)} {t : Mask X} {a : Hyperplane X}
local instance instDecidableEqHyperplane_wNMSQTDoubleDotRedWallLifting : DecidableEq (Hyperplane X) := Classical.decEq _

omit [Fintype L] [Finite V] in
/-- The red cube over a black wall vertex in a mixed incidence
contains a red face whose base is that entire wall vertex. -/
theorem red_subcube_above_wall_vertex (u : WallSite (D := D) (t := t) o a) (is_line : WallVertex u)
    {Q : Peripheral X} (R : RedCube Q) (attach : Face u.val.val.face R.base) :
    ∃ S : RedCube Q, RedCube.Face S R ∧ S.base = u.val.val.face := by
  let C := u.val.val.face
  obtain ⟨p,q,edge,shape⟩ := is_line
  have axes_edge : C.axes = {axisOf edge} := congrArg Cube.axes shape
  have member : a ∈ ({axisOf edge} : Finset _) := (congrArg (a ∈ ·) axes_edge).mp u.property
  have axis : C.axes = {a} :=
    axes_edge.trans (congrArg (fun h : Hyperplane X => ({h} : Finset _)) (Finset.mem_singleton.mp member).symm)
  let along := C.edge (Finset.empty_subset _) u.property (Finset.notMem_empty _)
  have reads : axisOf along = a := (C.edges ∅ (Finset.empty_subset _) a u.property (Finset.notMem_empty _)).choose_spec
  have exact_cube : line along = C := eq_of_axes_initial
    ((congrArg (fun h : Hyperplane X => ({h} : Finset _)) reads).trans axis.symm) (line_start along)
  obtain ⟨S,inside,base⟩ := RedCube.red_face_above_initial_edge R C attach a u.property along
  exact ⟨S,inside,base.trans exact_cube⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.CubicalGeometry.Depth
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup

variable {G L V I : Type} [GroupLaw G] [Fintype L] [Finite V]
variable {E : L → L → Prop} {X : Local E V} {o : V}
variable {D : Finset (Hyperplane X)} {t : Mask X} {a : Hyperplane X}
variable (e : G ≃* loops X o) (P : I → Subgroup G) (Z : I → Peripheral X) (p : PeripheralFrame X o Z)

variable [∀ i,Finite (Z i).W]

/-- A red lift of the black wall vertex belongs to the lifted red
cube with the same red label whenever their projections are comparable. -/
theorem red_site_le_above_wall_vertex (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
    (c : Coset P) (A R : RedCube (Z c.label)) (u v : AugmentedSite Z (o,0))
    (shape_u : u.face = originalRed Z c.label A) (shape_v : v.face = originalRed Z c.label R)
    (u_tag : Cube.AtPeripheralOrigin e P Z p c A (siteCoordinate Z (o,0) u))
    (v_tag : Cube.AtPeripheralOrigin e P Z p c R (siteCoordinate Z (o,0) v))
    (w : Cube.WallSite (D := D) (t := t) o a) (at_w : Cube.WallVertex w)
    (low : blackProjection Z (o,0) u = w.val.val)
    (seen : blackProjection Z (o,0) u ≤ blackProjection Z (o,0) v) :
    u ≤ v := by
  have v_base : (blackProjection Z (o,0) v).face = R.base := congrArg (project Z) shape_v
  have face : Cube.Face w.val.val.face R.base := by
    have chosen := seen.choose
    change Cube.Face (blackProjection Z (o,0) u).face (blackProjection Z (o,0) v).face at chosen
    rwa [low,v_base] at chosen
  obtain ⟨S,sub,base⟩ := Cube.red_subcube_above_wall_vertex w at_w R face
  obtain ⟨u',shape',shadow⟩ := augmented_site_of_projection Z (o,0) (originalRed Z c.label S) w.val.val base
  have le : u' ≤ v := by
    apply augmented_le_of_projected_le Z (o,0) sy ir
    · rw [shape',shape_v]
      exact Cell.Face.red c.label sub
    · rwa [shadow,←low]
  have u'_tag := (red_elevation_of_le e P Z p sy ir c u' v shape' shape_v le).mpr v_tag
  have eq : u = u' :=
    red_site_eq_of_elevation e P Z p sy ir c A S u u' shape_u shape' (low.trans shadow.symm) u_tag u'_tag
  exact eq.symm ▸ le

end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.red_site_le_above_wall_vertex

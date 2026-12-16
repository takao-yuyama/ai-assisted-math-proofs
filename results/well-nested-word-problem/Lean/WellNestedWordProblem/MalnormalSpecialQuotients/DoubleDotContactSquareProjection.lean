import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotContactSquares
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotCubeUniqueness

/-! The red square along a transverse contact lies over the
actual black square in the augmented finite model. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.CubicalGeometry.Depth
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup
noncomputable section

variable {G L V I : Type} [GroupLaw G] [Fintype L] [Finite V]
variable {E : L → L → Prop} {X : Local E V} (o : V)
variable {D : Finset (Hyperplane X)} {t : Mask X} {a : Hyperplane X}
variable (e : G ≃* loops X o) (P : I → Subgroup G) (Z : I → Peripheral X) (p : PeripheralFrame X o Z)
variable [∀ i,Finite (Z i).W]
local instance instDecidableEqHyperplane_wNMSQTDoubleDotContactSquareProjection : DecidableEq (Hyperplane X) := Classical.decEq _

omit [Fintype L] [Finite V] in
private theorem same_wall_from_initial {k : L} {x y u v : V}
    (r : X.edge k x y) (s : X.edge k u v) (source : x = u) :
    wall X k r = wall X k s := by
  subst u
  have eq := (X.injective_edges k).next r s
  subst v
  rfl

/-- If a square beginning at the given origin stays over the two
genuine transverse contacts, it has a red square directly over it. -/
theorem red_contact_square_above
    (b : EdgeCarrierLabel (D := D) (t := t) o a) (c : Coset P)
    (x y : sites X o) (hx : x.val ∈ contactOrigins o a e P Z p b c)
    (hy : y.val ∈ contactOrigins o a e P Z p b c) (k : L)
    (near : y.val = x.val * gen E k) (comm : E (color X a) k) (rev : E k (color X a))
    (apart : color X a ≠ k)
    (C : Cube X) {z : V} (cutting_edge : X.edge (color X a) (proj X o x) z)
    (axis : wall X (color X a) cutting_edge = a)
    (link_edge : X.edge k (proj X o x) (proj X o y))
    (axes : C.axes = {a,wall X k link_edge})
    (start : C.corner ∅ = (proj X o x,CutLocal.sheet X o x)) :
    ∃ R : RedCube (Z c.label), R.base = C ∧ AtPeripheralOrigin e P Z p c R x.val := by
  obtain ⟨u,v,w,z,hu,hv,hw,hz,uv,uw,vz,wz⟩ :=
    red_square_at_contact_origins o a e P Z p b c hx hy k near comm
  let Q := Z c.label
  let base := CutLocal.sheet X o x
  let R := RedCube.square comm rev apart uv uw vz wz base
  have start_uv : Q.vertex (proj Q.Y (p c.label) u) = proj X o x :=
    peripheral_support_project e P Z p c x u hu
  have axis_uv : wall X _ (Q.map_edge _ uv) = a :=
    (same_wall_from_initial (Q.map_edge _ uv) cutting_edge start_uv).trans axis
  have axis_uw : wall X _ (Q.map_edge _ uw) = wall X k link_edge :=
    same_wall_from_initial (Q.map_edge _ uw) link_edge start_uv
  have same_axes : R.base.axes = C.axes := by
    change {wall X _ (Q.map_edge _ uv),wall X _ (Q.map_edge _ uw)} = C.axes
    rw [axis_uv,axis_uw,axes]
  have initial : R.base.corner ∅ = C.corner ∅ := by
    rw [start]
    simpa [R,RedCube.square,Cube.box,Cube.corner,base] using
      (Prod.ext start_uv rfl : (Q.vertex (proj Q.Y (p c.label) u),base) = (proj X o x,base))
  refine ⟨R,eq_of_axes_initial same_axes initial,u,?_,hu⟩
  simp [R,RedCube.square]

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube.red_contact_square_above

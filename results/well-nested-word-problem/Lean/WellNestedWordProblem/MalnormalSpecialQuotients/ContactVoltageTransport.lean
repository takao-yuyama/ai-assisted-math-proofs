import WellNestedWordProblem.MalnormalSpecialQuotients.ContactQuotientAction
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinInheritedWallSpread
import WellNestedWordProblem.MalnormalSpecialQuotients.PhysicalCollarCrossings

/-! The invariant voltage model carries the signed local action of
the entire framed vertex group. Its projected edges therefore
transport the finite hyperplane labels used by the collar turns. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall
open WellNestedWordProblem.CubicalGeometry.SquarePaths
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {A R : Type} [GroupLaw A] [Group R] [Finite R] {seeds : List (Set A)}
local instance instMulActionOrientedWalls_wNMSQTContactVoltageTransport : MulAction A (OrientedWalls seeds) := orientedWallAction seeds
variable {N : Subgroup A} [N.Normal] [N.FiniteIndex] {disc : Discrete seeds}
local instance instFiniteOrbitSubtypeMemSubgroupOrientedWalls_wNMSQTContactVoltageTransport : Finite (Orbit N (OrientedWalls seeds)) := finitely_many_oriented_wall_orbits N
local notation "Mv" => (translatePrincipalSite disc)
local notation "Cross" => (finiteCrossingLabels (point N (V:=OrientedWalls seeds)) (oppositeWallOrbit N (seeds:=seeds)))
local notation "Label" => (WallOrbitAlphabet (seeds:=seeds) N)
local notation "Perm" => (ambientWallAlphabetPerm (seeds:=seeds) N)
local notation "Pos" => (ambientWallLabelPositive (seeds:=seeds) N)

variable (K : ContactArtinChart N disc)
variable (ρ : Artin (finiteCrossingLabels (point N (V:=OrientedWalls seeds))
  (oppositeWallOrbit N (seeds:=seeds))) →* R)
local instance instFiniteV_wNMSQTContactVoltageTransport : Finite K.V := K.finite
local notation "Q" => ((A⧸N)→R)
local notation "π" => (ambientArtinVoltage N disc K.noSwap ρ)
local notation "Y" => (finiteCover K.model π)
local notation "root" => (groupSite disc 1)

def ContactArtinChart.refinedChart : Vertices seeds≃sites Y (K.origin,1) :=
  let eq := sites_finiteCover (X:=K.model) π K.origin 1
  K.chart.trans {
    toFun := fun x=>⟨x.val,eq.symm ▸ x.property⟩
    invFun := fun x=>⟨x.val,eq ▸ x.property⟩
    left_inv := fun _=>Subtype.ext rfl
    right_inv := fun _=>Subtype.ext rfl }

theorem ContactArtinChart.refined_chart_coordinates (x : Vertices seeds) :
    (K.refinedChart ρ x).val=(K.chart x).val := rfl

def ContactArtinChart.moveVoltageVertex (g : A) : K.V×Q→K.V×Q :=
  fun p=>(K.moveVertex g p.1,fun i=>π (K.chart (Mv g root)).val i*p.2 (i*QuotientGroup.mk g))

theorem ContactArtinChart.move_voltage_projection (g : A) (x : Vertices seeds) :
    K.moveVoltageVertex ρ g (proj Y (K.origin,1) (K.refinedChart ρ x))=
      proj Y (K.origin,1) (K.refinedChart ρ (Mv g x)) := by
  apply Prod.ext
  · change K.moveVertex g (proj Y (K.origin,1) (K.refinedChart ρ x)).1=
      (proj Y (K.origin,1) (K.refinedChart ρ (Mv g x))).1
    rw [←voltage_projection_original,←voltage_projection_original]
    exact K.move_vertex_on_projection g x
  · funext i
    change π (K.chart (Mv g root)).val i*(proj Y (K.origin,1) (K.refinedChart ρ x)).2 (i*QuotientGroup.mk g)=
      (proj Y (K.origin,1) (K.refinedChart ρ (Mv g x))).2 i
    simp only [voltage_projection_coordinates,one_mul,K.refined_chart_coordinates]
    have aff := K.affine g x
    change (K.chart (Mv g x)).val=(K.chart (Mv g root)).val*
      ambientWallArtinEquiv N disc g (K.chart x).val at aff
    rw [aff,map_mul,Pi.mul_apply]
    exact congrArg (fun q : R=>π (K.chart (Mv g root)).val i*q)
      (invariant_voltage_reading (finiteAmbientArtinAction N K.noSwap disc) ρ (QuotientGroup.mk g) i (K.chart x).val).symm

private theorem voltage_step_formula {V : Type} (X : Local Cross V) (ν : Artin Cross→*Q)
    (a : Label) (s : Bool) {x y : V×Q} (base : step X s a x.1 y.1)
    (advance : y.2=x.2*ν (letter Cross (a,s))) : step (finiteCover X ν) s a x y := by
  cases s
  · change (finiteCover X ν).edge a y x
    have back : x.2=y.2*ν (gen Cross a) := by
      change y.2=x.2*ν ((gen Cross a)⁻¹) at advance
      rw [map_inv] at advance
      rw [advance,inv_mul_cancel_right]
    exact lift_edge X ν a y.2 x.2 base back
  · exact lift_edge X ν a x.2 y.2 base advance

theorem ContactArtinChart.move_voltage_vertex_signed (g : A) (a : Label) {x y : K.V×Q}
    (edge : (Y).edge a x y) :
    step Y (Pos g a) (Perm g a) (K.moveVoltageVertex ρ g x) (K.moveVoltageVertex ρ g y) := by
  apply voltage_step_formula
  · exact K.move_vertex_signed_local g a edge.choose
  · funext i
    have eq := congrFun (edge_value K.model π a edge) (i*QuotientGroup.mk g)
    change π (K.chart (Mv g root)).val i*y.2 (i*QuotientGroup.mk g)=
      (π (K.chart (Mv g root)).val i*x.2 (i*QuotientGroup.mk g))*
        π (letter Cross (Perm g a,Pos g a)) i
    have generator : ambientWallArtinEquiv N disc g (gen Cross a)=letter Cross (Perm g a,Pos g a) :=
      ambient_wall_artin_equiv_maps_letter N disc g (a,true)
    have move := invariant_voltage_reading (finiteAmbientArtinAction N K.noSwap disc) ρ
      (QuotientGroup.mk g) i (gen Cross a)
    change π (ambientWallArtinEquiv N disc g (gen Cross a)) i =
      π (gen Cross a) (i*QuotientGroup.mk g) at move
    rw [←generator,move,mul_assoc]
    exact congrArg (fun q : R=>π (K.chart (Mv g root)).val i*q) eq

def ContactArtinChart.moveFiniteWall (g : A) : Hyperplane Y→Hyperplane Y :=
  transportedHyperplane Y Y (K.moveVoltageVertex ρ g) (Perm g) (Pos g)
    (K.move_voltage_vertex_signed ρ g) (fun a b h=>h.imp
      ((ambient_wall_alphabet_preserves_crossing N disc g a b).mp)
      ((ambient_wall_alphabet_preserves_crossing N disc g b a).mp))

private theorem crossed_of_same_endpoints {V : Type} (X : Local Cross V) (s : Bool) (a : Label)
    {x y x' y' : V} (hx : x=x') (hy : y=y')
    (e : step X s a x y) (f : step X s a x' y') :
    crossed X s a x y e=crossed X s a x' y' f := by
  subst x'
  subst y'
  rfl

theorem ContactArtinChart.move_finite_wall_on_projected_edge (g : A) (a : Label)
    {x y : Vertices seeds} (e : (Y).edge a
      (proj Y (K.origin,1) (K.refinedChart ρ x)) (proj Y (K.origin,1) (K.refinedChart ρ y))) :
    ∃ f : step Y (Pos g a) (Perm g a)
        (proj Y (K.origin,1) (K.refinedChart ρ (Mv g x))) (proj Y (K.origin,1) (K.refinedChart ρ (Mv g y))),
      K.moveFiniteWall ρ g (wall Y a e)=crossed Y (Pos g a) (Perm g a)
        (proj Y (K.origin,1) (K.refinedChart ρ (Mv g x))) (proj Y (K.origin,1) (K.refinedChart ρ (Mv g y))) f := by
  have m := K.move_voltage_vertex_signed ρ g a e
  rw [K.move_voltage_projection ρ g x,K.move_voltage_projection ρ g y] at m
  refine ⟨m,?_⟩
  unfold ContactArtinChart.moveFiniteWall
  rw [transported_hyperplane_on_edge]
  exact crossed_of_same_endpoints Y _ _ (K.move_voltage_projection ρ g x)
    (K.move_voltage_projection ρ g y) _ _

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.ContactArtinChart.move_finite_wall_on_projected_edge

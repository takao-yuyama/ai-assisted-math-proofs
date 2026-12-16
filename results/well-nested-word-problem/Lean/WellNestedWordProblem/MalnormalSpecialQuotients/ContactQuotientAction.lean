import WellNestedWordProblem.MalnormalSpecialQuotients.ContactArtinDevelopment
import WellNestedWordProblem.MalnormalSpecialQuotients.SignedHyperplaneTransport

/-! Translation on the actual contact development descends to a
signed local map on the finite normal contact model. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot
open WellNestedWordProblem.CubicalGeometry.SquarePaths
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {A : Type} [GroupLaw A] {seeds : List (Set A)}
local instance instMulActionOrientedWalls_wNMSQTContactQuotientAction : MulAction A (OrientedWalls seeds) := orientedWallAction seeds
variable {N : Subgroup A} [N.Normal] [N.FiniteIndex] {disc : Discrete seeds}
local instance instFiniteOrbitSubtypeMemSubgroupOrientedWalls_wNMSQTContactQuotientAction : Finite (Orbit N (OrientedWalls seeds)) := finitely_many_oriented_wall_orbits N
def translatePrincipalSite (disc : Discrete seeds) (g : A) (x : Vertices seeds) : Vertices seeds :=
  (vertexAction disc).smul g x

local notation "Mv" => (translatePrincipalSite disc)
local notation "Cross" => (finiteCrossingLabels (point N (V:=OrientedWalls seeds)) (oppositeWallOrbit N (seeds:=seeds)))
local notation "Label" => (WallOrbitAlphabet (seeds:=seeds) N)
local notation "Perm" => (ambientWallAlphabetPerm (seeds:=seeds) N)
local notation "Pos" => (ambientWallLabelPositive (seeds:=seeds) N)

variable (K : ContactArtinChart N disc)
local instance instFiniteV_wNMSQTContactQuotientAction : Finite K.V := K.finite

def ContactArtinChart.moveVertex (g : A) : K.V→K.V :=
  letI := vertexAction disc
  letI := normalOrbitAction (V:=Vertices seeds) N
  fun u=>K.quotientVertices.symm (g • K.quotientVertices u)

theorem ContactArtinChart.move_vertex_on_projection (g : A) (x : Vertices seeds) :
    K.moveVertex g (proj K.model K.origin (K.chart x))=
      proj K.model K.origin (K.chart (Mv g x)) := by
  let _ := vertexAction disc
  apply K.quotientVertices.injective
  rw [moveVertex,Equiv.apply_symm_apply,K.projects,K.projects]
  rfl

theorem ContactArtinChart.project_signed_coordinate_step (a : Label) (s : Bool) {x y : Vertices seeds}
    (step' : (K.chart y).val=(K.chart x).val*letter Cross (a,s)) :
    step K.model s a (proj K.model K.origin (K.chart x)) (proj K.model K.origin (K.chart y)) := by
  have projected {u v : sites K.model K.origin} (h : v.val=u.val*gen Cross a) :
      K.model.edge a (proj K.model K.origin u) (proj K.model K.origin v) := by
    have p := (reaches K.model K.origin u).reverse.append (reaches K.model K.origin v)
    rw [h,inv_mul_cancel_left] at p
    exact positive_edge_of_path K.model a p
  cases s
  · have back : (K.chart x).val=(K.chart y).val*gen Cross a := by
      change (K.chart y).val=(K.chart x).val*(gen Cross a)⁻¹ at step'
      rw [step',inv_mul_cancel_right]
    exact projected back
  · exact projected step'

theorem ContactArtinChart.move_coordinate_step (g : A) (a : Label) {x y : Vertices seeds}
    (edge : (K.chart y).val=(K.chart x).val*gen Cross a) :
    (K.chart (Mv g y)).val=(K.chart (Mv g x)).val*letter Cross (Perm g a,Pos g a) := by
  let _ := vertexAction disc
  change (K.chart (g • y)).val=(K.chart (g • x)).val*letter Cross (Perm g a,Pos g a)
  rw [K.affine g y,K.affine g x,edge,map_mul,mul_assoc]
  congr 2
  change ambientWallArtinEquiv N disc g (letter Cross (a,true))=_
  simpa only [signedLetterMap,ite_true] using ambient_wall_artin_equiv_maps_letter N disc g (a,true)

theorem ContactArtinChart.move_vertex_signed_local (g : A) (a : Label) {u v : K.V}
    (edge : K.model.edge a u v) :
    step K.model (Pos g a) (Perm g a) (K.moveVertex g u) (K.moveVertex g v) := by
  let _ := vertexAction disc
  let x := (K.quotientVertices u).out
  have up : proj K.model K.origin (K.chart x)=u := by
    apply K.quotientVertices.injective
    rw [K.projects]
    exact Quotient.out_eq _
  have p : Path K.model K.origin ((K.chart x).val*gen Cross a) v :=
    (reaches K.model K.origin (K.chart x)).append (Path.forward a (up.symm ▸ edge))
  let y := K.chart.symm ⟨_,⟨v,p⟩⟩
  have read : K.chart y=(⟨_,⟨v,p⟩⟩ : sites K.model K.origin) := K.chart.apply_symm_apply _
  have coords : (K.chart y).val=(K.chart x).val*gen Cross a := congrArg Subtype.val read
  have vp : proj K.model K.origin (K.chart y)=v := proj_of_path K.model _ (read.symm ▸ p)
  rw [←up,←vp,K.move_vertex_on_projection,K.move_vertex_on_projection]
  exact K.project_signed_coordinate_step (Perm g a) (Pos g a) (K.move_coordinate_step g a coords)

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.ContactArtinChart.move_vertex_signed_local

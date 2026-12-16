import WellNestedWordProblem.MalnormalSpecialQuotients.ContactArtinDevelopment
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinConnectedWallParity

/-! The contact chart is an isometry because its positive Artin
edges are exactly the signed dual edges. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall
open WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.Hull
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {A : Type} [GroupLaw A] {seeds : List (Set A)}
local instance instMulActionOrientedWalls_wNMSQTContactChartMetric : MulAction A (OrientedWalls seeds) := orientedWallAction seeds
variable {N : Subgroup A} [N.Normal] [N.FiniteIndex] {disc : Discrete seeds}
local instance instFiniteOrbitSubtypeMemSubgroupOrientedWalls_wNMSQTContactChartMetric : Finite (Orbit N (OrientedWalls seeds)) := finitely_many_oriented_wall_orbits N

theorem ContactArtinChart.edges_iff_unit_distance (K : ContactArtinChart N disc)
    (x y : Vertices seeds) : (dualGraph seeds).Adj x.val y.val ↔
    (metric K.model K.origin).d (K.chart x) (K.chart y)=1 := by
  classical
  let _ : Finite K.V := K.finite
  let _ : Fintype (WallOrbitAlphabet (seeds:=seeds) N) := Fintype.ofFinite _
  obtain ⟨P,_,edges⟩ := K.labeled
  have positive (x y : Vertices seeds) {a : WallOrbitAlphabet (seeds:=seeds) N}
      (h : signedLocalEdge P a true x y) : (metric K.model K.origin).d (K.chart x) (K.chart y)=1 := by
    have eq := (edges a x y).mp h
    have path := (reaches K.model K.origin (K.chart x)).reverse.append (reaches K.model K.origin (K.chart y))
    rw [eq,inv_mul_cancel_left] at path
    let d : ArtinDevelopedEdge K.model K.origin :=
      ⟨a,⟨K.chart x,K.chart y,eq,positive_edge_of_path K.model a path⟩⟩
    have count := developed_artin_metric_is_separator_count K.ir d.2.initial d.2.terminal
    rw [developed_artin_edge_crosses_its_wall d,Set.ncard_singleton] at count
    exact count
  constructor
  · intro adj
    by_cases h : P.sign (discardedHalfspace adj)=true
    · exact positive x y ⟨adj,rfl,h⟩
    · rw [(metric K.model K.origin).symm]
      exact positive y x (reverse_signedLocalEdge P ⟨adj,rfl,Bool.eq_false_iff.mpr h⟩)
  · intro step
    obtain ⟨a,d,⟨first,last⟩|⟨first,last⟩⟩ := developed_metric_unit_is_native_edge step
    · exact ((edges a x y).mpr (first ▸ last ▸ d.advance)).choose
    · exact (((edges a y x).mpr (first ▸ last ▸ d.advance)).choose).symm

theorem ContactArtinChart.isometric (K : ContactArtinChart N disc) (x y : Vertices seeds) :
    (metric K.model K.origin).d (K.chart x) (K.chart y)=(regionDistance (principal seeds 1)).d x y := by
  let _ := K.finite
  let full : Set (Vertices seeds) := Set.univ
  let forget : full≃Vertices seeds := {
    toFun := Subtype.val,invFun := fun x=>⟨x,Set.mem_univ _⟩,
    left_inv := fun _=>rfl,right_inv := fun _=>rfl }
  let read := forget.trans K.chart
  have cv : Convex (regionDistance (principal seeds 1)) full := fun _ _ _ _ _ _=>Set.mem_univ _
  exact developed_convex_chamber_chart_isometric cv read
    (fun a b=>K.edges_iff_unit_distance a.val b.val) (forget.symm x) (forget.symm y)

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.ContactArtinChart.isometric

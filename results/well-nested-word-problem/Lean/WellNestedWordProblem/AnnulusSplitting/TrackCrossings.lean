import WellNestedWordProblem.AnnulusSplitting.TrackComponents
import WellNestedWordProblem.AnnulusSplitting.TrackTriangles

/-! The signed crossing counts on the one-skeleton agree with passage
through the geometric components of the half-level. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set SimpleGraph WellNestedWordProblem.GraphEnds WNExternal.OpenAI.Polyhedron
open scoped Topology

noncomputable section

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} (v : Voltage K G) (a : G)

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusTrackCrossings : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {S : Set (V × Geometry.Schreier.Vertex a)}

/-- The affine parameter of the midpoint of a lifted edge. -/
def edgeHalf : unitInterval := ⟨1/2, by norm_num, by norm_num⟩

theorem cutMidpoint_mem_track_iff (dim : ∀ cell ∈ K.faces, cell.card ≤ 3)
    (C : (midpointGraph v a S).ConnectedComponent) (e : CutEdge v a S) :
    cutMidpoint v a e ∈ track v a C ↔ e ∈ C.supp := by
  constructor
  · rintro ⟨_,f,hf,active⟩
    rcases activeEdges_eq_or_adj v a S dim (cutMidpoint_active v a e) active with eq | adj
    · exact eq.symm ▸ hf
    · exact (C.mem_supp_congr_adj adj).mpr hf
  · exact mem_track_of_midpoint v a

private theorem midpoint_reverse {x y : V × Geometry.Schreier.Vertex a} (edge : (liftedGraph v a).Adj x y)
    (hx : x ∉ S) (hy : y ∈ S) :
    liftedEdgePoint v a edge edgeHalf = cutMidpoint v a (S := S) ⟨(y,x),edge.symm,hy,hx⟩ := by
  let face := edge.1.2
  have xi : x.1 ∈ ({x.1,y.1} : Finset V) := by simp
  have yi : y.1 ∈ ({x.1,y.1} : Finset V) := by simp
  let e : CutEdge v a S := ⟨(y,x),edge.symm,hy,hx⟩
  have swap : faceMidpoint (K := K) xi yi = faceMidpoint (K := K) yi xi := by
    apply Subtype.ext (funext fun i => ?_)
    rw [faceMidpoint_coord,faceMidpoint_coord,add_comm]
  change v.liftFace face xi x.2 (faceMidpoint (K := K) xi yi) = cutMidpoint v a e
  rw [swap]
  exact liftFace_midpoint v a face e yi xi (root := x) xi (Or.inr rfl)

/-- On a directed geometric edge, count a crossing at its midpoint, signed
by the change of height, when the midpoint belongs to the chosen track. -/
def geometricCrossing (C : (midpointGraph v a S).ConnectedComponent)
    {x y : V × Geometry.Schreier.Vertex a} (edge : (liftedGraph v a).Adj x y) : ℤ :=
  open Classical in
  if liftedEdgePoint v a edge edgeHalf ∈ track v a C then crossingNumber S x y else 0

theorem selectedCrossing_eq_geometricCrossing (dim : ∀ cell ∈ K.faces, cell.card ≤ 3)
    (C : (midpointGraph v a S).ConnectedComponent)
    {x y : V × Geometry.Schreier.Vertex a} (edge : (liftedGraph v a).Adj x y) :
    selectedCrossing S (componentCrossingEdges C) x y = geometricCrossing v a C edge := by
  classical
  by_cases hx : x ∈ S
  · by_cases hy : y ∈ S
    · simp [selectedCrossing,geometricCrossing,crossingNumber,cutValue,hx,hy]
    · let e : CutEdge v a S := ⟨(x,y),edge,hx,hy⟩
      have mid : liftedEdgePoint v a edge edgeHalf = cutMidpoint v a e := rfl
      have iff : (x,y) ∈ componentCrossingEdges C ↔ e ∈ C.supp :=
        (mem_componentCrossingEdges_iff C e).trans
          (eq_comm.trans (C.mem_supp_iff e).symm)
      simp [selectedCrossing,geometricCrossing,crossingNumber,cutValue,hx,hy,mid,
        cutMidpoint_mem_track_iff v a dim,iff]
  · by_cases hy : y ∈ S
    · let e : CutEdge v a S := ⟨(y,x),edge.symm,hy,hx⟩
      have mid : liftedEdgePoint v a edge edgeHalf = cutMidpoint v a e :=
        midpoint_reverse v a edge hx hy
      have iff : (y,x) ∈ componentCrossingEdges C ↔ e ∈ C.supp :=
        (mem_componentCrossingEdges_iff C e).trans
          (eq_comm.trans (C.mem_supp_iff e).symm)
      simp [selectedCrossing,geometricCrossing,crossingNumber,cutValue,hx,hy,mid,
        cutMidpoint_mem_track_iff v a dim,iff]
    · simp [selectedCrossing,geometricCrossing,crossingNumber,cutValue,hx,hy]

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

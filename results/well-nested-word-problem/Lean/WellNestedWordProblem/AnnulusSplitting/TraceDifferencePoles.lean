import WellNestedWordProblem.AnnulusSplitting.TraceTailPoles
import WellNestedWordProblem.AnnulusSplitting.GeodesicCompatibility

/-! The two directions of one axis can be assigned to sides of an axis
with no common period. If the directions lie on different sides, they
give distinct components, with their respective poles. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusTraceDifferencePoles {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} (v : Voltage K G) (a b : G)
variable {S : Set (V × Geometry.Schreier.Vertex a)} {U : Set (V × Geometry.Schreier.Vertex b)}
variable (p : RegularCutEdge v a S → EdgePosition) (q : RegularCutEdge v b U → EdgePosition)

theorem exists_regular_trace_difference_tail_sides (m : Marking ev) (δ : ℕ)
    (hyperbolic : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (live : Function.Injective (fun z : ℤ => a^z))
    (trivial : ∀ i j : ℤ, a^i = b^j → a^i = 1)
    (left : FiniteCut (liftedGraph v a) S) (right : FiniteCut (liftedGraph v b) U)
    (connected : (regularMidpointGraph v a S).Preconnected) (e : RegularCutEdge v a S)
    {positive negative : Boundary (Geometry.wordDistance m) (1 : G)}
    (along : Shadows m (repr positive) (fun n => a^n))
    (against : Shadows m (repr negative) (fun n => a⁻¹^n)) :
    let W := cutGeodesicTrace v 1 p \ cutGeodesicTrace v 1 q
    ∃ xp ∈ W, ∃ xm ∈ W, ∃ bp bm : Bool,
      connectedComponentIn W xp ⊆ cutGeodesicSide v 1 q bp ∧
      connectedComponentIn W xm ⊆ cutGeodesicSide v 1 q bm ∧
      NearTraceRegion v m (connectedComponentIn W xp) positive ∧
      NearTraceRegion v m (connectedComponentIn W xm) negative ∧
      (∀ x, ¬ IsCompact (closure (connectedComponentIn W x)) →
        connectedComponentIn W x = connectedComponentIn W xp ∨
          connectedComponentIn W x = connectedComponentIn W xm) ∧
      (bp ≠ bm →
        connectedComponentIn W xp ≠ connectedComponentIn W xm ∧
        (∀ y, NearTraceRegion v m (connectedComponentIn W xp) y ↔ y = positive) ∧
        (∀ y, NearTraceRegion v m (connectedComponentIn W xm) y ↔ y = negative)) := by
  let X := cutGeodesicTrace v 1 p
  let Y := cutGeodesicTrace v 1 q
  let W := X \ Y
  have compact : IsCompact (X ∩ Y) := isCompact_regularCutGeodesicTraces_inter v a b trivial left right p q
  have eq : X \ (X ∩ Y) = W := by
    ext y
    simp only [W,mem_sdiff,mem_inter_iff]
    tauto
  have tails := exists_regular_trace_tail_components_with_poles v a live p m δ hyperbolic left connected e
    compact along against
  dsimp only at tails
  rw [show cutGeodesicTrace v 1 p \ (X ∩ Y) = W from eq] at tails
  obtain ⟨xp,hp,xm,hm,posNear,negNear,unique,classify,_⟩ := tails
  have componentSide (x : CosetCover v (1 : G)) :
      ∃ side : Bool, connectedComponentIn W x ⊆ cutGeodesicSide v 1 q side :=
    exists_cutGeodesicSide_of_preconnected v 1 q dim isPreconnected_connectedComponentIn
      (fun _ h => (connectedComponentIn_subset W x h).2)
  obtain ⟨bp,pos⟩ := componentSide xp
  obtain ⟨bm,neg⟩ := componentSide xm
  refine ⟨xp,hp,xm,hm,bp,bm,pos,neg,posNear,negNear,classify,fun different => ?_⟩
  have apart : Disjoint (cutGeodesicSide v 1 q bp) (cutGeodesicSide v 1 q bm) := by
    cases bp <;> cases bm
    · exact (different rfl).elim
    · exact (disjoint_cutGeodesicSides v 1 q).symm
    · exact disjoint_cutGeodesicSides v 1 q
    · exact (different rfl).elim
  have separate (equal : connectedComponentIn W xp = connectedComponentIn W xm) : False :=
    Set.disjoint_left.mp apart (pos (mem_connectedComponentIn hp))
      (neg (equal ▸ mem_connectedComponentIn hp))
  exact ⟨separate,unique separate⟩

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.exists_regular_trace_difference_tail_sides

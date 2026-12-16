import WellNestedWordProblem.AnnulusSplitting.LiftedTrack
import WNGraphMidpointComponentCut

/-! Separate the vertices of the universal cover by one lifted track.
The complete oriented edge boundary of the resulting side consists of
the track's own crossed edges. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set SimpleGraph WNExternal.OpenAI.Polyhedron WellNestedWordProblem.GraphEnds

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusLiftedSides {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} (v : Voltage K G) (a : G)

/-- A component of the lifted midpoint graph separates the vertices
into two infinite connected sides. -/
theorem exists_regular_component_cut
    [SimplyConnectedSpace (CosetCover v (1 : G))]
    (connected : (liftedGraph v (1 : G)).Preconnected)
    {S : Set (V × Geometry.Schreier.Vertex a)} (cut : FiniteCut (liftedGraph v a) S)
    (inside : ((liftedGraph v a).induce S).Preconnected)
    (outside : ((liftedGraph v a).induce Sᶜ).Preconnected)
    (C : (regularMidpointGraph v a S).ConnectedComponent) :
    ∃ U : Set (V × Geometry.Schreier.Vertex (1 : G)),
      crossingEdges (liftedGraph v 1) U = componentCrossingEdges C ∧
      U.Infinite ∧ Uᶜ.Infinite ∧
      ((liftedGraph v 1).induce U).Preconnected ∧ ((liftedGraph v 1).induce Uᶜ).Preconnected := by
  let π := identityGraphToCoset v a
  let c := componentCocycle v (1 : G) C
  obtain ⟨p,hp⟩ := C.nonempty_supp
  let e : C := ⟨p,hp⟩
  obtain ⟨h,along⟩ := exists_potential_of_zero_periods connected p.val.1 c.value
    (fun w => c.walkIntegral_loop w)
  let U : Set (V × Geometry.Schreier.Vertex (1 : G)) := {x | h p.val.1 ≤ h x}
  have edges : crossingEdges (liftedGraph v 1) U = componentCrossingEdges C :=
    threshold_crossingEdges_eq_component C h along e
  have constant {x y : V × Geometry.Schreier.Vertex (1 : G)} (adj : (liftedGraph v 1).Adj x y)
      (same : π x ∈ S ↔ π y ∈ S) : h x = h y := by
    have delta := along adj
    change x ∈ regularCutSide v a S ↔ y ∈ regularCutSide v a S at same
    change selectedCrossing (regularCutSide v a S) (componentCrossingEdges C) x y = _ at delta
    rw [selectedCrossing_eq_zero_of_same_side _ same] at delta
    omega
  have leftInf : U.Infinite :=
    (infinite_level_of_constant_on_side π (identityGraphToCoset_lift v a) cut.leftInfinite inside
      h p.property.2.1 (fun adj hx hy => constant adj (iff_of_true hx hy))).mono
      (fun _ hx => le_of_eq hx.symm)
  have rightLevel : {x | h x = h p.val.2}.Infinite :=
    infinite_level_of_constant_on_side π (identityGraphToCoset_lift v a) cut.rightInfinite outside
      h p.property.2.2 (fun adj hx hy => constant adj (iff_of_false hx hy))
  have drop : h p.val.2 = h p.val.1 - 1 := (component_potential_at_endpoints C h along e e).2
  have rightInf : Uᶜ.Infinite := rightLevel.mono (fun x (hx : h x = h p.val.2) (ge : h p.val.1 ≤ h x) => by omega)
  exact ⟨U,edges,leftInf,rightInf,preconnected_sides_of_component_crossingEdges connected C edges⟩

omit [Fintype V] in
/-- The vertices incident to the lifted track have finite image in the
cyclic quotient. -/
theorem image_frontier_regular_component_cut_finite
    {S : Set (V × Geometry.Schreier.Vertex a)} (cut : FiniteCut (liftedGraph v a) S)
    {C : (regularMidpointGraph v a S).ConnectedComponent} {U : Set (V × Geometry.Schreier.Vertex (1 : G))}
    (edges : crossingEdges (liftedGraph v 1) U = componentCrossingEdges C) :
    (identityGraphToCoset v a '' frontier (liftedGraph v 1) U).Finite := by
  classical
  let π := identityGraphToCoset v a
  have from_edge {x y : V × Geometry.Schreier.Vertex (1 : G)}
      (cross : (x,y) ∈ crossingEdges (liftedGraph v 1) U) : π x ∈ S ∧ π y ∉ S := by
    exact (componentCrossingEdges_subset C (edges ▸ cross)).2
  apply cut.finiteFrontier.subset
  rintro _ ⟨x,⟨y,adj,across⟩,rfl⟩
  refine ⟨π y,π.map_adj adj,?_⟩
  by_cases hx : x ∈ U
  · have hy : y ∉ U := fun hy => across (iff_of_true hx hy)
    obtain ⟨left,right⟩ := from_edge ⟨adj,hx,hy⟩
    exact fun same => right (same.mp left)
  · have hy : y ∈ U := by
      by_contra hy
      exact across (iff_of_false hx hy)
    obtain ⟨left,right⟩ := from_edge ⟨adj.symm,hy,hx⟩
    exact fun same => right (same.mpr left)

omit [Fintype V] in
/-- The stabilizer of a lifted midpoint component preserves its
oriented side. This uses the actual edge boundary to determine the
side, so it does not require a choice of primitive compatible with the
deck action. -/
theorem regular_component_cut_invariant (connected : (liftedGraph v (1 : G)).Preconnected)
    {S : Set (V × Geometry.Schreier.Vertex a)} {C : (regularMidpointGraph v a S).ConnectedComponent}
    {U : Set (V × Geometry.Schreier.Vertex (1 : G))}
    (edges : crossingEdges (liftedGraph v 1) U = componentCrossingEdges C)
    {g : G} (hg : g ∈ regularMidpointDeckStabilizer v a C) :
    translateVertex g ⁻¹' U = U := by
  let H := regularMidpointDeckStabilizer v a C
  have moves {k : G} (hk : k ∈ H) {p q : V × Geometry.Schreier.Vertex (1 : G)}
      (cross : (p,q) ∈ crossingEdges (liftedGraph v 1) U) :
      (translateVertex k p,translateVertex k q) ∈ crossingEdges (liftedGraph v 1) U := by
    obtain ⟨n,fixes,rfl⟩ := hk
    have member : (p,q) ∈ componentCrossingEdges C := edges ▸ cross
    obtain ⟨e,he,eq⟩ := member
    let f := translateRegularMidpointGraph v a S n
    change C.map f = C at fixes
    have moved : f e ∈ C.supp := by
      rw [← fixes,ConnectedComponent.mem_supp_iff,← ConnectedComponent.map_mk]
      rw [(C.mem_supp_iff e).mp he]
    have hit : (translateVertex (a ^ n) p,translateVertex (a ^ n) q) ∈ componentCrossingEdges C :=
      ⟨f e,moved,congrArg (fun ab => (translateVertex (a ^ n) ab.1,translateVertex (a ^ n) ab.2)) eq⟩
    exact edges.symm ▸ hit
  have back (p : V × Geometry.Schreier.Vertex (1 : G)) : translateVertex g⁻¹ (translateVertex g p) = p := by
    rw [← translateVertex_mul,inv_mul_cancel,translateVertex_one]
  have same : crossingEdges (liftedGraph v 1) (translateVertex g ⁻¹' U) =
      crossingEdges (liftedGraph v 1) U := by
    ext pair
    rcases pair with ⟨p,q⟩
    constructor
    · rintro ⟨adj,hp,hq⟩
      have push : (translateVertex g p,translateVertex g q) ∈ crossingEdges (liftedGraph v 1) U :=
        ⟨translateVertex_adj g adj,hp,hq⟩
      have pulled := moves (H.inv_mem hg) push
      rwa [back p,back q] at pulled
    · intro edge
      exact ⟨edge.1,(moves hg edge).2⟩
  obtain ⟨q,hq⟩ := C.nonempty_supp
  have exists_edge : (crossingEdges (liftedGraph v 1) U).Nonempty := ⟨q.val,edges.symm ▸ ⟨q,hq,rfl⟩⟩
  exact eq_of_crossingEdges_eq connected (same.symm ▸ exists_edge) same

end WellNestedWordProblem.AnnulusSplitting.Tracks

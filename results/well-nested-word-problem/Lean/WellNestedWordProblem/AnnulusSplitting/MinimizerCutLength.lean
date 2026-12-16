import WellNestedWordProblem.AnnulusSplitting.MinimalEmbeddedPattern
import WellNestedWordProblem.AnnulusSplitting.CutTotalLength

/-! A minimum essential normal pattern is a particular numbered cut
with the same length problem. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set SimpleGraph WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.Geometry.NormalPattern.NormalType

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusMinimizerCutLength {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G P : Type} [DecidableEq V] [Group G] {K : AbstractSimplicialComplex V}
variable (v : Voltage K G) (a : G) {S : Set (V × Geometry.Schreier.Vertex a)}

/-- If the pattern vertices number the crossed edges of a cut, their
pairing in a mixed face is forced. -/
theorem eq_reindex_cutNormalType_of_edge_eq
    (s : NormalType (LiftIncidence v (Geometry.Schreier.Vertex a)) P) (numbering : P ≃ CutEdge v a S)
    (edges : ∀ i, s.edge i = cutEdgeCell v a S (numbering i)) :
    s = (cutNormalType v a S).reindex numbering := by
  let t := cutNormalType v a S
  apply NormalType.eq_of_edge_eq_of_mate_eq (funext edges)
  intro g h gh
  let r := t.reindexGermEquiv numbering h
  have sameV : g.vertex = h.vertex := congrArg Prod.fst gh
  have sameF : g.face = h.face := congrArg Prod.snd gh
  have right : (cutEdgeCell v a S (numbering (s.other g).vertex)).Incidence r.face := by
    rw [← edges,show r.face = h.face from rfl,← sameF]
    exact s.other_incidence g
  have left_ne : numbering (s.other g).vertex ≠ r.vertex := by
    intro same
    have paired := numbering.injective (show numbering (s.other g).vertex = numbering h.vertex from same)
    exact s.other_edge g (congrArg s.edge (paired.trans sameV.symm))
  have right_ne : (t.other r).vertex ≠ r.vertex :=
    fun same => t.other_edge r (congrArg t.edge same)
  have mate := cutEdge_unique_other v a S r.property right (t.other_incidence r) left_ne right_ne
  have rmate := congrArg Germ.vertex (t.reindexGermEquiv_other numbering h)
  change numbering ((t.reindex numbering).other h).vertex = (t.other r).vertex at rmate
  exact Prod.ext (numbering.injective (mate.trans rmate.symm))
    ((s.other_face g).trans (sameF.trans (((t.reindex numbering).other_face h).symm)))

variable [Fintype V]

/-- A finite cut minimizing first edge weight and then total length
among cuts of the same weight. -/
structure ShortestCut (S : Set (V × Geometry.Schreier.Vertex a)) where
  cut : FiniteCut (liftedGraph v a) S
  positions : CutEdge v a S → EdgePosition
  weight : ∀ T, FiniteCut (liftedGraph v a) T →
    (crossingEdges (liftedGraph v a) S).ncard ≤ (crossingEdges (liftedGraph v a) T).ncard
  shortest : ∀ T (test : FiniteCut (liftedGraph v a) T) (p : CutEdge v a T → EdgePosition),
    (crossingEdges (liftedGraph v a) T).ncard = (crossingEdges (liftedGraph v a) S).ncard →
      cutTotalLength v a cut positions ≤ cutTotalLength v a test p

/-- A cut has the same length in the lifted-triangle sum as in the
projected normal-pattern formula with any numbering. -/
theorem cutTotalLength_eq_numbered_hyperbolicLength {n : ℕ}
    (cut : FiniteCut (liftedGraph v a) S) (numbering : Fin n ≃ CutEdge v a S)
    (p : CutEdge v a S → EdgePosition) :
    cutTotalLength v a cut p = hyperbolicLength K n
      ((LiftedCell.incidenceCover v (Geometry.Schreier.Vertex a)).project ((cutNormalType v a S).reindex numbering))
      (fun i => cutCoordinate v a (numbering i) (p (numbering i))) := by
  let _ : Finite (CutEdge v a S) := cut.finite_crossingEdges.to_subtype
  let t := cutNormalType v a S
  let π := LiftedCell.incidenceCover v (Geometry.Schreier.Vertex a)
  let _ := π.finite_germs t
  let _ := π.finite_germs (t.reindex numbering)
  let q (e : CutEdge v a S) := cutCoordinate v a e (p e)
  change cutTotalLength v a cut p = (π.project (t.reindex numbering)).totalLength (hyperbolicCost K) (q ∘ numbering)
  rw [π.project_totalLength (t.reindex numbering),t.totalLength_reindex]
  rfl

/-- The weight and length conditions for a shortest essential normal
pattern imply the cut minimality conditions used in uncrossing. -/
theorem exists_cut_of_shortest_edgeEssential_pattern {n : ℕ}
    {s : NormalType (LiftIncidence v (Geometry.Schreier.Vertex a)) (Fin n)}
    (p : Positions n) (essential : EssentialForEdgePaths v a s)
    (connected : (liftedGraph v a).Preconnected)
    (least : ∀ (m : ℕ) (r : NormalType (LiftIncidence v (Geometry.Schreier.Vertex a)) (Fin m)),
      EssentialForEdgePaths v a r → n ≤ m)
    (shortest : ∀ (r : NormalType (LiftIncidence v (Geometry.Schreier.Vertex a)) (Fin n)) (q : Positions n),
      EssentialForEdgePaths v a r →
      hyperbolicLength K n ((LiftedCell.incidenceCover v (Geometry.Schreier.Vertex a)).project s) p ≤
        hyperbolicLength K n ((LiftedCell.incidenceCover v (Geometry.Schreier.Vertex a)).project r) q) :
    ∃ (S : Set (V × Geometry.Schreier.Vertex a)) (cut : ShortestCut v a S)
      (numbering : Fin n ≃ CutEdge v a S),
      s = (cutNormalType v a S).reindex numbering ∧
      p = (fun i => cutCoordinate v a (numbering i) (cut.positions (numbering i))) := by
  obtain ⟨S,cut,numbering,edges⟩ := exists_cut_numbering_of_minimal_weight essential connected least
  let q (e : CutEdge v a S) := cutCoordinate v a e (p (numbering.symm e))
  have pattern := eq_reindex_cutNormalType_of_edge_eq v a s numbering edges
  have coords : p = (fun i => cutCoordinate v a (numbering i) (q (numbering i))) := by
    funext i
    simp [q]
  have weight : (crossingEdges (liftedGraph v a) S).ncard = n :=
    (Nat.card_congr numbering).symm.trans (by simp)
  refine ⟨S,⟨cut,q,?_,?_⟩,numbering,pattern,coords⟩
  · intro T test
    let _ := test.finite_crossingEdges.fintype
    let e := (Fintype.equivFin (CutEdge v a T)).symm
    have bound := least _ _ ((cutNormalType_essentialForEdgePaths v a T test connected).reindex v a e)
    rw [weight]
    change n ≤ Nat.card (CutEdge v a T)
    rw [Nat.card_eq_fintype_card]
    exact bound
  · intro T test places sameWeight
    let _ := test.finite_crossingEdges.fintype
    have cardT : Fintype.card (CutEdge v a T) = n := by
      rw [← Nat.card_eq_fintype_card]
      exact sameWeight.trans weight
    let e : Fin n ≃ CutEdge v a T := Fintype.equivOfCardEq (by simpa only [Fintype.card_fin] using cardT.symm)
    have allowed := (cutNormalType_essentialForEdgePaths v a T test connected).reindex v a e
    rw [cutTotalLength_eq_numbered_hyperbolicLength v a cut numbering q,
      cutTotalLength_eq_numbered_hyperbolicLength v a test e places,← pattern,← coords]
    exact shortest _ _ allowed

end
end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.eq_reindex_cutNormalType_of_edge_eq
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.cutTotalLength_eq_numbered_hyperbolicLength
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.exists_cut_of_shortest_edgeEssential_pattern

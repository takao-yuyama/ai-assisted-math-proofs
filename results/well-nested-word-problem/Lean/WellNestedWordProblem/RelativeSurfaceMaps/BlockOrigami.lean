import WellNestedWordProblem.RelativeSurfaceMaps.BlockClassPairing
import WellNestedWordProblem.RelativeSurfaceMaps.BipartiteBlockSum
import WellNestedWordProblem.RelativeSurfaceMaps.OrigamiQuotient

/-! Recover the essential origami of a glued family of vertex blocks. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing

open SimpleGraph WellNestedWordProblem.GraphPair WellNestedWordProblem.GraphPair.Whitehead
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E U : Type} {w : Multiword I E} (B : U → VertexBlock w)

abbrev edgeDiagram := BipartiteIncidence.blockSum (fun u => (B u).edgeIncidence)
abbrev vertexDiagram := BipartiteIncidence.blockSum (fun u => (B u).vertexIncidence)

namespace Matching

variable {B} [Finite U] (M : Matching B)

/-- The open relation is the disjoint union of the open relations in the blocks. -/
noncomputable def origami : M.peripheral.Origami where
  openSetoid := Setoid.ker (fun d => dartClass B true (M.rawDart d))
  open_label := by
    intro a d same
    exact (M.label_rawDart a).trans ((physicalLabel_of_class_eq B same).trans (M.label_rawDart d).symm)

theorem open_rel_iff (a d : Lit M.peripheral.E') :
    M.origami.openSetoid.r a d ↔
      dartClass B true (M.rawDart a) = dartClass B true (M.rawDart d) := Iff.rfl

theorem closed_rel_iff (a d : Lit M.peripheral.E') :
    M.origami.closedSetoid.r a d ↔
      dartClass B false (M.rawDart a) = dartClass B false (M.rawDart d) :=
  (M.closed_eq_iff_flip_open_eq a d).symm

private noncomputable def quotientClasses {S T : Type} (r : Setoid S) (f : S → T)
    (same : ∀ a d, r.r a d ↔ f a = f d) (onto : Function.Surjective f) :
    Quotient r ≃ T := by
  apply Equiv.ofBijective (Quotient.lift f (fun a d h => (same a d).mp h))
  constructor
  · intro a d
    refine Quotient.inductionOn₂ a d ?_
    intro a d h
    exact Quotient.sound ((same a d).mpr h)
  · intro t
    obtain ⟨s,rfl⟩ := onto t
    exact ⟨Quotient.mk r s,rfl⟩

noncomputable def openClasses : M.origami.Open ≃ DartClasses B true :=
  quotientClasses _ _ M.open_rel_iff ((dartClass_surjective B true).comp M.rawDart.surjective)

noncomputable def closedClasses : M.origami.Closed ≃ DartClasses B false :=
  quotientClasses _ _ M.closed_rel_iff ((dartClass_surjective B false).comp M.rawDart.surjective)

@[simp] theorem openClasses_mk (a : Lit M.peripheral.E') :
    M.openClasses (M.origami.openClass a) = dartClass B true (M.rawDart a) := rfl

@[simp] theorem closedClasses_mk (a : Lit M.peripheral.E') :
    M.closedClasses (M.origami.closedClass a) = dartClass B false (M.rawDart a) := rfl

noncomputable def edgeDiagramMap : M.origami.edgeIncidence.Map (edgeDiagram B) where
  left := M.openClasses
  right := M.closedClasses
  edge := M.rawDart
  left_edge _ := rfl
  right_edge _ := rfl

noncomputable def vertexDiagramMap : M.origami.vertexIncidence.Map (vertexDiagram B) where
  left := id
  right := M.closedClasses
  edge := M.rawDart
  left_edge := M.initial_rawDart
  right_edge _ := rfl

/-- The local consistency paths survive gluing after the designated
physical edge is deleted. -/
theorem origami_local : M.origami.Local := by
  intro e a d ea ed
  obtain ⟨⟨u,e⟩,rfl⟩ := M.rawDart.symm.surjective e
  obtain ⟨⟨v,a⟩,rfl⟩ := M.rawDart.symm.surjective a
  obtain ⟨⟨z,d⟩,rfl⟩ := M.rawDart.symm.surjective d
  have openA : dartClass B true ⟨u,e⟩ = dartClass B true ⟨v,a⟩ := by
    simpa only [Equiv.apply_symm_apply] using (M.open_rel_iff _ _).mp ea
  have openD : dartClass B true ⟨u,e⟩ = dartClass B true ⟨z,d⟩ := by
    simpa only [Equiv.apply_symm_apply] using (M.open_rel_iff _ _).mp ed
  have atA : u = v := congrArg Sigma.fst openA
  have atD : u = z := congrArg Sigma.fst openD
  subst v
  subst z
  have link := (B u).local_consistency e a d
    ((dartClass_sameBlock B true e a).mp openA) ((dartClass_sameBlock B true e d).mp openD)
  apply ConnectedComponent.sound
  apply M.vertexDiagramMap.reflect_without_reachable Function.injective_id
    M.closedClasses.injective M.rawDart.bijective
  change ((vertexDiagram B).without (M.rawDart (M.rawDart.symm ⟨u,e⟩))).graph.Reachable
    (.inl (initialEnd M.source M.target (M.rawDart.symm ⟨u,a⟩)))
    (.inl (initialEnd M.source M.target (M.rawDart.symm ⟨u,d⟩)))
  have edge : M.rawDart (M.rawDart.symm ⟨u,e⟩) = ⟨u,e⟩ :=
    M.rawDart.apply_symm_apply _
  have left : initialEnd M.source M.target (M.rawDart.symm ⟨u,a⟩) = physicalSite B ⟨u,a⟩ :=
    (M.initial_rawDart _).trans (congrArg (physicalSite B) (M.rawDart.apply_symm_apply _))
  have right : initialEnd M.source M.target (M.rawDart.symm ⟨u,d⟩) = physicalSite B ⟨u,d⟩ :=
    (M.initial_rawDart _).trans (congrArg (physicalSite B) (M.rawDart.apply_symm_apply _))
  rw [edge,left,right]
  exact link.map (BipartiteIncidence.includeWithout (fun u => (B u).vertexIncidence) u e).hom

/-- Both incidence diagrams of the glued origami are forests. -/
theorem origami_essential : M.origami.Essential where
  edgeForest := M.edgeDiagramMap.reflect_forest M.openClasses.injective M.closedClasses.injective
    M.rawDart.injective (BipartiteIncidence.blockSum_forest _ (fun u => (B u).edge_forest))
  vertexForest := M.vertexDiagramMap.reflect_forest Function.injective_id M.closedClasses.injective
    M.rawDart.injective (BipartiteIncidence.blockSum_forest _ (fun u => (B u).vertex_forest))
  local_consistency := M.origami_local

/-- Quotient edge components retain the block of their initial end. -/
noncomputable def edgeBlocks : M.origami.EdgeComponent ≃ Σ u, (B u).edgeIncidence.Component :=
  (M.edgeDiagramMap.reindexComponents M.openClasses.bijective M.closedClasses.bijective
    M.rawDart.surjective).trans (BipartiteIncidence.blockComponents _)

@[simp] theorem edgeBlocks_mk (a : Lit M.peripheral.E') :
    M.edgeBlocks (M.origami.edgeComponent a) =
      ⟨(M.rawDart a).1,(B (M.rawDart a).1).edgeComponent (M.rawDart a).2⟩ := rfl

private noncomputable def oneVertexPerBlock : (Σ u, (B u).vertexIncidence.Component) ≃ U := by
  apply Equiv.ofBijective Sigma.fst
  constructor
  · rintro ⟨u,c⟩ ⟨v,d⟩ eq
    change u = v at eq
    subst v
    have connected : c = d := by
      refine ConnectedComponent.ind₂ ?_ c d
      intro a b
      exact ConnectedComponent.sound ((B u).vertex_connected.preconnected a b)
    subst d
    rfl
  · intro u
    obtain ⟨v⟩ := (B u).vertex_connected.nonempty
    exact ⟨⟨u,(B u).vertexIncidence.graph.connectedComponentMk v⟩,rfl⟩

/-- Each original vertex block becomes one quotient vertex. -/
noncomputable def vertexBlocks : M.origami.VertexComponent ≃ U :=
  (M.vertexDiagramMap.reindexComponents Function.bijective_id M.closedClasses.bijective
    M.rawDart.surjective).trans ((BipartiteIncidence.blockComponents _).trans (oneVertexPerBlock (B := B)))

@[simp] theorem vertexBlocks_mk (v : M.peripheral.V) :
    M.vertexBlocks (M.origami.vertexComponent v) = v.1 := rfl

end Matching
end WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.Matching.origami_essential
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.Matching.edgeBlocks_mk
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.Matching.vertexBlocks_mk

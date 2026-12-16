import WellNestedWordProblem.RelativeSurfaceMaps.OrigamiFoldGraph
import WellNestedWordProblem.RelativeSurfaceMaps.OrigamiFoldPaths
import Mathlib.Data.Setoid.Basic

/-! Push an essential origami through a fold, and identify the two quotients. -/

/-! The open and closed equivalence classes after a single fold. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami.FoldStep

open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Polygon

variable {I E : Type} {w : Multiword I E} {H : PeripheralGraph w} {A : Origami H}
variable (F : A.FoldStep) (essential : A.Essential)

/-- Folding merges the open classes of the two reversed darts. -/
noncomputable def openMerge : AttachmentForest Unit A.Open :=
  AttachmentForest.one (A.openClass (flip F.first)) (A.openClass (flip F.second))
    (F.flip_open_ne essential)

noncomputable abbrev openImage (a : Lit H.E') : (F.openMerge essential).Root :=
  (F.openMerge essential).terminal (A.openClass a)

theorem openImage_eq_iff (a b : Lit H.E') :
    F.openImage essential a = F.openImage essential b ↔
      A.openSetoid.r a b ∨
        (A.openSetoid.r a (flip F.first) ∧ A.openSetoid.r b (flip F.second)) ∨
        (A.openSetoid.r a (flip F.second) ∧ A.openSetoid.r b (flip F.first)) := by
  have class_eq (u v : Lit H.E') : A.openClass u = A.openClass v ↔ A.openSetoid.r u v :=
    ⟨Quotient.exact, Quotient.sound⟩
  simpa only [openImage, openMerge, class_eq] using
    (AttachmentForest.one_terminal_eq_iff (A.openClass (flip F.first))
      (A.openClass (flip F.second)) (F.flip_open_ne essential) (A.openClass a) (A.openClass b))

theorem openImage_labels {a b : Lit H.E'} (same : F.openImage essential a = F.openImage essential b) :
    H.dartLabel a = H.dartLabel b := by
  have flips : H.dartLabel (flip F.first) = H.dartLabel (flip F.second) :=
    congrArg WellNestedWordProblem.GraphPair.opposite (A.open_label F.related)
  rcases (F.openImage_eq_iff essential a b).mp same with old | ⟨one, two⟩ | ⟨one, two⟩
  · exact A.open_label old
  · exact (A.open_label one).trans (flips.trans (A.open_label two).symm)
  · exact (A.open_label one).trans (flips.symm.trans (A.open_label two).symm)

variable (separated : A.SeparatesVisits)

theorem openImage_congr {a b : Lit H.E'}
    (same : F.dartMap essential separated a = F.dartMap essential separated b) :
    F.openImage essential a = F.openImage essential b := by
  rcases (F.dartMap_eq_iff essential separated a b).mp same with
    h | ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩
  · rw [h]
  · exact congrArg (F.openMerge essential).terminal ((congrArg A.openClass ha).trans
      (F.open_eq.trans (congrArg A.openClass hb.symm)))
  · exact congrArg (F.openMerge essential).terminal ((congrArg A.openClass ha).trans
      (F.open_eq.symm.trans (congrArg A.openClass hb.symm)))
  · rw [ha, hb]
    exact (F.openMerge essential).terminal_child ()
  · rw [ha, hb]
    exact ((F.openMerge essential).terminal_child ()).symm

noncomputable def foldedOpenImage : Lit (F.folded essential separated).E' → (F.openMerge essential).Root :=
  F.openImage essential ∘ F.dartSection essential separated

@[simp] theorem foldedOpenImage_mk (a : Lit H.E') :
    F.foldedOpenImage essential separated (F.dartMap essential separated a) = F.openImage essential a :=
  F.openImage_congr essential separated (F.dart_section essential separated _)

theorem foldedOpenImage_surjective :
    Function.Surjective (F.foldedOpenImage essential separated) := by
  intro c
  obtain ⟨a, eq⟩ := A.openClass_surjective c.val
  refine ⟨F.dartMap essential separated a, (F.foldedOpenImage_mk essential separated a).trans ?_⟩
  exact (congrArg (F.openMerge essential).terminal eq).trans ((F.openMerge essential).terminal_root c)

/-- The pushforward open relation, evaluated on actual folded darts. -/
noncomputable def pushed : Origami (F.folded essential separated) where
  openSetoid := Setoid.ker (F.foldedOpenImage essential separated)
  open_label h := F.openImage_labels essential h

theorem pushed_open_iff (a b : Lit H.E') :
    (F.pushed essential separated).openSetoid.r
      (F.dartMap essential separated a) (F.dartMap essential separated b) ↔
      F.openImage essential a = F.openImage essential b := by
  change F.foldedOpenImage essential separated (F.dartMap essential separated a) =
    F.foldedOpenImage essential separated (F.dartMap essential separated b) ↔ _
  rw [F.foldedOpenImage_mk, F.foldedOpenImage_mk]

noncomputable def pushedOpenEquiv : (F.pushed essential separated).Open ≃ (F.openMerge essential).Root :=
  Setoid.quotientKerEquivOfSurjective _ (F.foldedOpenImage_surjective essential separated)

noncomputable def openMap : A.Open → (F.pushed essential separated).Open :=
  (F.pushedOpenEquiv essential separated).symm ∘ (F.openMerge essential).terminal

theorem openMap_mk (a : Lit H.E') :
    F.openMap essential separated (A.openClass a) =
      (F.pushed essential separated).openClass (F.dartMap essential separated a) := by
  apply (F.pushedOpenEquiv essential separated).injective
  change (F.pushedOpenEquiv essential separated)
    ((F.pushedOpenEquiv essential separated).symm (F.openImage essential a)) =
      F.foldedOpenImage essential separated (F.dartMap essential separated a)
  rw [Equiv.apply_symm_apply, F.foldedOpenImage_mk]

theorem openMap_surjective : Function.Surjective (F.openMap essential separated) :=
  (F.pushedOpenEquiv essential separated).symm.surjective.comp
    (fun r => ⟨r.val, (F.openMerge essential).terminal_root r⟩)

theorem openMap_eq_iff (c d : A.Open) :
    F.openMap essential separated c = F.openMap essential separated d ↔
      c = d ∨ (c = A.openClass (flip F.first) ∧ d = A.openClass (flip F.second)) ∨
        (c = A.openClass (flip F.second) ∧ d = A.openClass (flip F.first)) :=
  ((F.pushedOpenEquiv essential separated).symm.injective.eq_iff).trans
    (AttachmentForest.one_terminal_eq_iff _ _ (F.flip_open_ne essential) c d)

noncomputable def closedMap : A.Closed → (F.pushed essential separated).Closed :=
  (F.pushed essential separated).openClosed ∘ F.openMap essential separated ∘ A.openClosed.symm

theorem closedMap_mk (a : Lit H.E') :
    F.closedMap essential separated (A.closedClass a) =
      (F.pushed essential separated).closedClass (F.dartMap essential separated a) := by
  simp only [closedMap, Function.comp_apply, A.openClosed_symm_mk, F.openMap_mk,
    Origami.openClosed_mk, F.dartMap_flip, flip_twice]

theorem closedMap_surjective : Function.Surjective (F.closedMap essential separated) :=
  (F.pushed essential separated).openClosed.surjective.comp
    ((F.openMap_surjective essential separated).comp A.openClosed.symm.surjective)

theorem closedMap_eq_iff (c d : A.Closed) :
    F.closedMap essential separated c = F.closedMap essential separated d ↔
      c = d ∨ (c = A.closedClass F.first ∧ d = A.closedClass F.second) ∨
        (c = A.closedClass F.second ∧ d = A.closedClass F.first) := by
  change (F.pushed essential separated).openClosed
        (F.openMap essential separated (A.openClosed.symm c)) =
      (F.pushed essential separated).openClosed (F.openMap essential separated (A.openClosed.symm d)) ↔ _
  rw [(F.pushed essential separated).openClosed.injective.eq_iff, F.openMap_eq_iff]
  simp only [Equiv.symm_apply_eq, Equiv.apply_symm_apply, A.openClosed_mk, flip_twice]

theorem card_open : Nat.card (F.pushed essential separated).Open + 1 = Nat.card A.Open := by
  let : Finite A.Open := Finite.of_surjective A.openClass A.openClass_surjective
  rw [Nat.card_congr (F.pushedOpenEquiv essential separated)]
  exact AttachmentForest.one_card_root _ _ (F.flip_open_ne essential)

theorem card_closed : Nat.card (F.pushed essential separated).Closed + 1 = Nat.card A.Closed := by
  rw [← Nat.card_congr (F.pushed essential separated).openClosed, ← Nat.card_congr A.openClosed]
  exact F.card_open essential separated

end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami.FoldStep

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami.FoldStep.pushed_open_iff
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami.FoldStep.closedMap_eq_iff

/-! The two incidence forests after a single fold. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami.FoldStep

open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E : Type} {w : Multiword I E} {H : PeripheralGraph w} {A : Origami H}
variable (F : A.FoldStep) (essential : A.Essential) (separated : A.SeparatesVisits)

noncomputable def edgeIncidenceMap :
    BipartiteIncidence.Map A.edgeIncidence (F.pushed essential separated).edgeIncidence where
  left := F.openMap essential separated
  right := F.closedMap essential separated
  edge := F.dartMap essential separated
  left_edge := F.openMap_mk essential separated
  right_edge := F.closedMap_mk essential separated

noncomputable def vertexIncidenceMap :
    BipartiteIncidence.Map A.vertexIncidence (F.pushed essential separated).vertexIncidence where
  left := (F.vertices essential).terminal
  right := F.closedMap essential separated
  edge := F.dartMap essential separated
  left_edge d := ((F.fold essential separated).origin d).symm
  right_edge := F.closedMap_mk essential separated

private theorem constant_on_pair {X Y Z : Type} {p : X → Y} {a b : X} (f : X → Z)
    (fibres : ∀ u v, p u = p v ↔ u = v ∨ (u = a ∧ v = b) ∨ (u = b ∧ v = a))
    (agrees : f a = f b) {u v : X} (same : p u = p v) : f u = f v := by
  rcases (fibres u v).mp same with eq | ⟨one,two⟩ | ⟨one,two⟩
  · exact congrArg f eq
  · simpa only [one,two] using agrees
  · simpa only [one,two] using agrees.symm

private theorem edge_closed_component :
    A.edgeIncidence.rightComponent (A.closedClass F.first) =
      A.edgeIncidence.rightComponent (A.closedClass F.second) :=
  (A.edgeIncidence.edge_component F.first).symm.trans
    ((congrArg A.edgeIncidence.leftComponent F.open_eq).trans
      (A.edgeIncidence.edge_component F.second))

private theorem edge_open_component :
    A.edgeIncidence.leftComponent (A.openClass (flip F.first)) =
      A.edgeIncidence.leftComponent (A.openClass (flip F.second)) :=
  (A.edgeIncidence.edge_component (flip F.first)).trans
    ((congrArg A.edgeIncidence.rightComponent F.flip_closed_eq).trans
      (A.edgeIncidence.edge_component (flip F.second)).symm)

private theorem vertex_closed_component :
    A.vertexIncidence.rightComponent (A.closedClass F.first) =
      A.vertexIncidence.rightComponent (A.closedClass F.second) :=
  (A.vertexIncidence.edge_component F.first).symm.trans
    ((congrArg A.vertexComponent F.sameOrigin).trans
      (A.vertexIncidence.edge_component F.second))

/-- The folds of the open and closed classes preserve the edge components. -/
noncomputable def edgeComponents :
    A.EdgeComponent ≃ (F.pushed essential separated).EdgeComponent :=
  Equiv.ofBijective (F.edgeIncidenceMap essential separated).componentMap
    ((F.edgeIncidenceMap essential separated).componentMap_bijective
      (F.openMap_surjective essential separated) (F.closedMap_surjective essential separated)
      (F.dart_surjective essential separated)
      (constant_on_pair A.edgeIncidence.leftComponent
        (F.openMap_eq_iff essential separated) F.edge_open_component)
      (constant_on_pair A.edgeIncidence.rightComponent
        (F.closedMap_eq_iff essential separated) F.edge_closed_component))

/-- The folds of the original vertices and the closed classes
preserve the vertex components. -/
noncomputable def vertexComponents :
    A.VertexComponent ≃ (F.pushed essential separated).VertexComponent :=
  Equiv.ofBijective (F.vertexIncidenceMap essential separated).componentMap
    ((F.vertexIncidenceMap essential separated).componentMap_bijective
      (F.vertex_surjective essential separated) (F.closedMap_surjective essential separated)
      (F.dart_surjective essential separated)
      (F.vertexComponent_eq essential)
      (constant_on_pair A.vertexIncidence.rightComponent
        (F.closedMap_eq_iff essential separated) F.vertex_closed_component))

@[simp] theorem edgeComponents_mk (a : Lit H.E') :
    F.edgeComponents essential separated (A.edgeComponent a) =
      (F.pushed essential separated).edgeComponent (F.dartMap essential separated a) :=
  congrArg (F.pushed essential separated).edgeIncidence.leftComponent
    (F.openMap_mk essential separated a)

@[simp] theorem vertexComponents_mk (v : H.V) :
    F.vertexComponents essential separated (A.vertexComponent v) =
      (F.pushed essential separated).vertexComponent ((F.vertices essential).terminal v) := rfl

private theorem card_darts :
    Nat.card (Lit (F.folded essential separated).E') + 2 = Nat.card (Lit H.E') := by
  have count := F.card_physical_edges essential separated
  simp only [Lit, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
  omega

/-- After folding, the edge incidence graph is again a forest of physical edges. -/
theorem pushed_edge_forest : (F.pushed essential separated).edgeIncidence.IsForest := by
  have old : Nat.card A.EdgeComponent + Nat.card (Lit H.E') = Nat.card A.Open + Nat.card A.Closed :=
    A.edgeIncidence.card_components_add_edges essential.edgeForest
  have classes := Nat.card_congr (F.edgeComponents essential separated)
  have darts := F.card_darts essential separated
  have o := F.card_open essential separated
  have c := F.card_closed essential separated
  apply (F.pushed essential separated).edgeIncidence.isForest_of_card_components_add_edges
  change Nat.card (F.pushed essential separated).EdgeComponent + Nat.card (Lit (F.folded essential separated).E') =
    Nat.card (F.pushed essential separated).Open + Nat.card (F.pushed essential separated).Closed
  omega

/-- After folding, the vertex incidence graph is again a forest of physical edges. -/
theorem pushed_vertex_forest : (F.pushed essential separated).vertexIncidence.IsForest := by
  have old : Nat.card A.VertexComponent + Nat.card (Lit H.E') = Nat.card H.V + Nat.card A.Closed :=
    A.vertexIncidence.card_components_add_edges essential.vertexForest
  have classes := Nat.card_congr (F.vertexComponents essential separated)
  have darts := F.card_darts essential separated
  have v := F.card_vertices essential separated
  have c := F.card_closed essential separated
  apply (F.pushed essential separated).vertexIncidence.isForest_of_card_components_add_edges
  change Nat.card (F.pushed essential separated).VertexComponent + Nat.card (Lit (F.folded essential separated).E') =
    Nat.card (F.folded essential separated).V + Nat.card (F.pushed essential separated).Closed
  omega

theorem pushed_separates : (F.pushed essential separated).SeparatesVisits := by
  intro s t same phase
  have comp (u : H.Visit) :
      (F.pushed essential separated).vertexComponent ((F.folded essential separated).vertex u) =
        F.vertexComponents essential separated (A.vertexComponent (H.vertex u)) := by
    rw [(F.fold essential separated).graph_vertex u, F.vertexComponents_mk]
    rfl
  exact separated ((F.vertexComponents essential separated).injective
    (((comp s).symm.trans same).trans (comp t))) phase

end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami.FoldStep

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami.FoldStep.edgeComponents_mk
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami.FoldStep.pushed_edge_forest
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami.FoldStep.pushed_vertex_forest
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami.FoldStep.pushed_separates

/-! The local consistency condition descends under a single fold. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami.FoldStep

open SimpleGraph WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E : Type} {w : Multiword I E} {H : PeripheralGraph w} {A : Origami H}
variable (F : A.FoldStep) (essential : A.Essential) (separated : A.SeparatesVisits)

/-- The old open classes joined by the fold on reversed darts. -/
private def Joined (a : Lit H.E') : Prop :=
  A.openSetoid.r a (flip F.first) ∨ A.openSetoid.r a (flip F.second)

private theorem original_open_of_unjoined {e a : Lit H.E'} (unjoined : ¬ F.Joined e)
    (same : F.openImage essential e = F.openImage essential a) : A.openSetoid.r e a := by
  rcases (F.openImage_eq_iff essential e a).mp same with old | ⟨cross,_⟩ | ⟨cross,_⟩
  · exact old
  · exact (unjoined (Or.inl cross)).elim
  · exact (unjoined (Or.inr cross)).elim

private theorem joined_of_same_image {e a : Lit H.E'} (joined : F.Joined e)
    (same : F.openImage essential e = F.openImage essential a) : F.Joined a := by
  rcases (F.openImage_eq_iff essential e a).mp same with old | ⟨_,cross⟩ | ⟨_,cross⟩
  · have back := A.openSetoid.iseqv.symm old
    exact joined.imp (A.openSetoid.iseqv.trans back) (A.openSetoid.iseqv.trans back)
  · exact Or.inr cross
  · exact Or.inl cross

private noncomputable abbrev originWithout (e a : Lit H.E') :
    ((F.pushed essential separated).vertexIncidence.without (F.dartMap essential separated e)).Component :=
  ((F.pushed essential separated).vertexIncidence.without
    (F.dartMap essential separated e)).leftComponent
      (initialEnd (F.folded essential separated).src (F.folded essential separated).dst
        (F.dartMap essential separated a))

private theorem map_path_avoiding {e a b : Lit H.E'}
    (p : A.vertexIncidence.graph.Walk (A.VertexNode a) (A.VertexNode b))
    (avoids : ∀ d, F.dartMap essential separated d = F.dartMap essential separated e →
      A.vertexIncidence.physicalEdge d ∉ p.edges) :
    F.originWithout essential separated e a = F.originWithout essential separated e b := by
  let M := F.vertexIncidenceMap essential separated
  have reach := M.reachable_without (F.pushed_vertex_forest essential separated)
    (F.dartMap essential separated e) p avoids
  have point (d : Lit H.E') :
      M.node (A.VertexNode d) =
        (F.pushed essential separated).VertexNode (F.dartMap essential separated d) :=
    congrArg Sum.inl (M.left_edge d)
  rw [point a, point b] at reach
  exact ConnectedComponent.sound reach

private theorem origin_from_unjoined {e a : Lit H.E'} (unjoined : ¬ F.Joined e)
    (same : F.openImage essential e = F.openImage essential a) :
    F.originWithout essential separated e e = F.originWithout essential separated e a := by
  have rel := F.original_open_of_unjoined essential unjoined same
  refine F.map_path_avoiding essential separated (A.openPath essential.local_consistency rel).val ?_
  intro d sameDart
  have old := F.original_open_of_unjoined essential unjoined
    (F.openImage_congr essential separated sameDart).symm
  exact A.openPath_avoids essential rel (A.openSetoid.iseqv.symm old)

private theorem origin_from_side {e r s a : Lit H.E'} (closed : A.closedClass r = A.closedClass s)
    (different : r ≠ s) (ra : A.openSetoid.r r a)
    (preimages : ∀ d, F.dartMap essential separated d = F.dartMap essential separated e →
      A.openSetoid.r d r ∨ A.openSetoid.r d s) :
    F.originWithout essential separated e r = F.originWithout essential separated e a := by
  refine F.map_path_avoiding essential separated (A.openPath essential.local_consistency ra).val ?_
  intro d eq
  rcases preimages d eq with same | other
  · exact A.openPath_avoids essential ra same
  · exact A.openPath_avoids_adjacent_class essential closed different ra (A.openSetoid.iseqv.symm other)

private theorem origin_from_joined {e a : Lit H.E'} (joined : F.Joined e)
    (same : F.openImage essential e = F.openImage essential a) :
    F.originWithout essential separated e (flip F.first) = F.originWithout essential separated e a := by
  have preimages (d : Lit H.E') (eq : F.dartMap essential separated d = F.dartMap essential separated e) :
      F.Joined d :=
    F.joined_of_same_image essential joined (F.openImage_congr essential separated eq).symm
  rcases F.joined_of_same_image essential joined same with a₁ | a₂
  · exact F.origin_from_side essential separated F.flip_closed_eq F.flip_ne
      (A.openSetoid.iseqv.symm a₁) preimages
  · have source : F.originWithout essential separated e (flip F.first) =
        F.originWithout essential separated e (flip F.second) := by
      unfold originWithout
      rw [F.dartMap_flip_pair]
    exact source.trans (F.origin_from_side essential separated F.flip_closed_eq.symm F.flip_ne.symm
      (A.openSetoid.iseqv.symm a₂) (fun d eq => (preimages d eq).symm))

/-- After the fold, all origins in each new open class remain
connected when any physical edge of that class is deleted. -/
theorem pushed_local : (F.pushed essential separated).Local := by
  intro e u v one two
  obtain ⟨e, rfl⟩ := F.dart_surjective essential separated e
  obtain ⟨u, rfl⟩ := F.dart_surjective essential separated u
  obtain ⟨v, rfl⟩ := F.dart_surjective essential separated v
  have eu := (F.pushed_open_iff essential separated e u).mp one
  have ev := (F.pushed_open_iff essential separated e v).mp two
  change F.originWithout essential separated e u = F.originWithout essential separated e v
  by_cases h : F.Joined e
  · exact (F.origin_from_joined essential separated h eu).symm.trans
      (F.origin_from_joined essential separated h ev)
  · exact (F.origin_from_unjoined essential separated h eu).symm.trans
      (F.origin_from_unjoined essential separated h ev)

/-- The folded graph carries an essential origami. -/
theorem pushed_essential : (F.pushed essential separated).Essential :=
  ⟨F.pushed_edge_forest essential separated, F.pushed_vertex_forest essential separated,
    F.pushed_local essential separated⟩

end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami.FoldStep

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami.FoldStep.pushed_local
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami.FoldStep.pushed_essential

/-! The quotients before and after a fold are isomorphic, with a
commuting square of the actual graph projections. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami.FoldStep

open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Polygon

variable {I E : Type} {w : Multiword I E} {H : PeripheralGraph w} {A : Origami H}
variable (F : A.FoldStep) (essential : A.Essential) (separated : A.SeparatesVisits)

private theorem edgeLabel_image (c : A.EdgeComponent) :
    (F.pushed essential separated).edgeLabel (F.edgeComponents essential separated c) = A.edgeLabel c := by
  obtain ⟨a, rfl⟩ := A.edgeComponent_surjective c
  rw [F.edgeComponents_mk, A.edgeLabel_mk, Origami.edgeLabel_mk]
  exact Prod.ext ((F.fold essential separated).projection.label a.1) rfl

/-- The equivalence on edge components restricts to the physical
edges, using their fixed orientation. -/
noncomputable def quotientEdges :
    A.PositiveEdge ≃ (F.pushed essential separated).PositiveEdge :=
  Equiv.subtypeEquiv (F.edgeComponents essential separated) fun c => by
    rw [F.edgeLabel_image]

theorem quotientEdges_mk (e : H.E') :
    F.quotientEdges essential separated (A.positiveEdge e) =
      (F.pushed essential separated).positiveEdge ((F.fold essential separated).projection.edgeMap e) :=
  Subtype.ext (F.edgeComponents_mk essential separated (e,true))

private abbrev originalGlobal := A.global_of_local essential.local_consistency

private abbrev pushedGlobal : (F.pushed essential separated).Global :=
  (F.pushed essential separated).global_of_local (F.pushed_local essential separated)

/-- The isomorphism of origami quotients as a projection of marked
graphs. Its vertex, edge and visit maps are bijective. -/
noncomputable def quotientProjection :
    Projection (A.quotient (originalGlobal essential) separated)
      ((F.pushed essential separated).quotient (F.pushedGlobal essential separated)
        (F.pushed_separates essential separated)) where
  vertexMap := F.vertexComponents essential separated
  edgeMap := F.quotientEdges essential separated
  visitMap := Equiv.refl _
  source c := by
    obtain ⟨e, rfl⟩ := A.positiveEdge_surjective c
    change F.vertexComponents essential separated
        (A.quotientSource (originalGlobal essential) (A.positiveEdge e)) =
      (F.pushed essential separated).quotientSource (F.pushedGlobal essential separated)
        (F.quotientEdges essential separated (A.positiveEdge e))
    rw [A.source_positiveEdge, F.quotientEdges_mk, Origami.source_positiveEdge, F.vertexComponents_mk]
    exact congrArg (F.pushed essential separated).vertexComponent ((F.fold essential separated).projection.source e)
  target c := by
    obtain ⟨e, rfl⟩ := A.positiveEdge_surjective c
    change F.vertexComponents essential separated
        (A.quotientTarget (originalGlobal essential) (A.positiveEdge e)) =
      (F.pushed essential separated).quotientTarget (F.pushedGlobal essential separated)
        (F.quotientEdges essential separated (A.positiveEdge e))
    rw [A.target_positiveEdge, F.quotientEdges_mk, Origami.target_positiveEdge, F.vertexComponents_mk]
    exact congrArg (F.pushed essential separated).vertexComponent ((F.fold essential separated).projection.target e)
  label e := congrArg Prod.fst (F.edgeLabel_image essential separated e.val)
  next _ := rfl
  phase _ := rfl
  dart s := Prod.ext (F.quotientEdges_mk essential separated (H.dart s).1) rfl

theorem quotientProjection_bijective :
    Function.Bijective (F.quotientProjection essential separated).vertexMap ∧
      Function.Bijective (F.quotientProjection essential separated).edgeMap :=
  ⟨(F.vertexComponents essential separated).bijective, (F.quotientEdges essential separated).bijective⟩

private theorem projections_equal {S T : PeripheralGraph w} {P Q : Projection S T}
    (vertices : P.vertexMap = Q.vertexMap) (edges : P.edgeMap = Q.edgeMap)
    (visits : P.visitMap = Q.visitMap) : P = Q := by
  cases P
  cases Q
  cases vertices
  cases edges
  cases visits
  rfl

/-- Projecting to the origami quotient factors through the fold and
the pushed origami quotient. -/
theorem quotient_factorization :
    (A.projection (originalGlobal essential) separated).trans (F.quotientProjection essential separated) =
      (F.fold essential separated).projection.trans
        ((F.pushed essential separated).projection (F.pushedGlobal essential separated)
          (F.pushed_separates essential separated)) :=
  projections_equal (funext (F.vertexComponents_mk essential separated))
    (funext (F.quotientEdges_mk essential separated)) rfl

end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami.FoldStep

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami.FoldStep.quotient_factorization

import WellNestedWordProblem.RelativeSurfaceMaps.LiftedFoldMatching
import WellNestedWordProblem.RelativeSurfaceMaps.PeripheralFoldQuotient

/-! Lift one elementary fold of an unfolded base graph through an
immersion. The result is again an immersion over the folded base,
with the same peripheral degree and Euler defect. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.TurnPartition

open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E : Type} {w : Multiword I E} {H G : PeripheralGraph w} {d : ℕ}
variable {a : Lit G.E'} (B : TurnPartition G a) (C : VisitCover H B.graph d)

private noncomputable def afterVertex (v : H.V) : G.V := B.projection.vertexMap (C.vertexMap v)
private noncomputable def afterVisit (s : H.Visit) : G.Visit := B.projection.visitMap (C.visitMap s)

private theorem after_site (s : H.Visit) :
    B.afterVertex C (H.vertex s) = G.vertex (B.afterVisit C s) :=
  (congrArg B.projection.vertexMap (C.site s)).trans (B.projection.vertex (C.visitMap s))

private theorem after_phase (s : H.Visit) :
    G.phase (B.afterVisit C s) = H.phase s :=
  (B.projection.phase (C.visitMap s)).trans (C.phase s)

variable {C} (D : C.Immersion)

private noncomputable def afterEdge (e : H.E') : G.E' := B.projection.edgeMap (D.edgeMap e)

private theorem after_origin (e : H.E') (b : Bool) :
    B.afterVertex C (initialEnd H.src H.dst (e,b)) = initialEnd G.src G.dst (B.afterEdge D e,b) :=
  (congrArg B.projection.vertexMap (D.origin e b)).trans (B.projection.origin (D.edgeMap e,b))

private theorem after_label (e : H.E') : G.label (B.afterEdge D e) = H.label e :=
  (B.projection.label (D.edgeMap e)).trans (D.label e).symm

private theorem same_vertex_image (p : B.FoldMatch D) :
    B.afterVertex C ((B.vertexMatching D).child p) = B.afterVertex C ((B.vertexMatching D).parent p) := by
  change B.projection.vertexMap (C.vertexMap (initialEnd H.src H.dst (p.newEdge,a.2))) =
    B.projection.vertexMap (C.vertexMap (initialEnd H.src H.dst (p.oldEdge,a.2)))
  rw [B.new_origin D p.newLabel,B.old_origin D p.oldLabel]
  rfl

private theorem same_edge_image (p : B.FoldMatch D) :
    B.afterEdge D p.newEdge = B.afterEdge D p.oldEdge := by
  change forgetEdge a (D.edgeMap p.newEdge) = forgetEdge a (D.edgeMap p.oldEdge)
  rw [p.newLabel,p.oldLabel]
  rfl

private theorem same_endpoint_root (p : B.FoldMatch D) (b : Bool) :
    (B.vertexMatching D).forest.terminal (initialEnd H.src H.dst (p.newEdge,b)) =
      (B.vertexMatching D).forest.terminal (initialEnd H.src H.dst (p.oldEdge,b)) := by
  by_cases atSplit : b = a.2
  · subst b
    exact (B.vertexMatching D).forest.terminal_child p
  · have atShared : b = !a.2 := by cases b <;> cases s : a.2 <;> simp_all
    subst b
    exact congrArg (B.vertexMatching D).forest.terminal p.shared

/-- Record the simultaneous edge and vertex identifications in the
graph above one elementary base fold. -/
noncomputable def liftedFold : FoldPairs H (B.FoldMatch D) where
  vertices := (B.vertexMatching D).forest
  edges := (B.edgeMatching D).forest
  source p := B.same_endpoint_root D p true
  target p := B.same_endpoint_root D p false
  label p := (B.after_label D p.newEdge).symm.trans
    ((congrArg G.label (B.same_edge_image D p)).trans (B.after_label D p.oldEdge))
  separated := by
    intro s t joined phase
    have at_ := (B.vertexMatching D).forest.map_eq_of_terminal_eq
      (B.afterVertex C) (B.same_vertex_image D) joined
    have same := G.separated (((B.after_site C s).symm.trans at_).trans (B.after_site C t))
      ((B.after_phase C s).trans (phase.trans (B.after_phase C t).symm))
    have lift : C.visitMap s = C.visitMap t := B.projection.visitMap.injective same
    have original : C.vertexMap (H.vertex s) = C.vertexMap (H.vertex t) :=
      (C.site s).trans ((congrArg B.graph.vertex lift).trans (C.site t).symm)
    exact H.separated (B.vertex_terminal_same_site D joined original) phase

/-- The peripheral cover after the two matched identifications. Its
fibres are the same fibres, reindexed by the base fold's visit map. -/
noncomputable def foldedCover : VisitCover (B.liftedFold D).graph G d where
  vertexMap v := B.afterVertex C v.val
  visitMap s := B.afterVisit C s
  fiber s := (C.fiber (B.projection.visitMap.symm s)).trans (Equiv.subtypeEquivRight
    (fun _ => ⟨fun h => (congrArg B.projection.visitMap h).trans (B.projection.visitMap.apply_symm_apply s),
      fun h => B.projection.visitMap.injective (h.trans (B.projection.visitMap.apply_symm_apply s).symm)⟩))
  next s := (congrArg B.projection.visitMap (C.next s)).trans (B.projection.next (C.visitMap s))
  site s := ((congrArg (fun u : (B.liftedFold D).vertices.Root => B.afterVertex C u.val)
    ((B.liftedFold D).graph_vertex s)).trans ((B.vertexMatching D).forest.map_terminal (B.afterVertex C)
      (B.same_vertex_image D) (H.vertex s))).trans (B.after_site C s)
  phase s := B.after_phase C s

private theorem root_origin (e : (B.liftedFold D).edges.Root) (b : Bool) :
    initialEnd (B.liftedFold D).graph.src (B.liftedFold D).graph.dst (e,b) =
      (B.vertexMatching D).forest.terminal (initialEnd H.src H.dst (e.val,b)) := by
  cases b <;> rfl

private theorem roots_same (b : Bool) {e f : (B.liftedFold D).edges.Root}
    (label : B.afterEdge D e.val = B.afterEdge D f.val)
    (site : initialEnd (B.liftedFold D).graph.src (B.liftedFold D).graph.dst (e,b) =
      initialEnd (B.liftedFold D).graph.src (B.liftedFold D).graph.dst (f,b)) : e = f :=
  ((((B.liftedFold D).edges.terminal_root e).symm.trans
    (B.fold_collision D b label (((B.root_origin D e b).symm.trans site).trans (B.root_origin D f b)))).trans
    ((B.liftedFold D).edges.terminal_root f))

/-- Folding the lifted matched pairs gives an immersion over the
old base, with the canonical edge, vertex and visit maps. -/
noncomputable def foldedImmersion : (B.foldedCover D).Immersion where
  edgeMap e := B.afterEdge D e.val
  source e := ((B.vertexMatching D).forest.map_terminal (B.afterVertex C) (B.same_vertex_image D)
    (H.src e.val)).trans (B.after_origin D e.val true)
  target e := ((B.vertexMatching D).forest.map_terminal (B.afterVertex C) (B.same_vertex_image D)
    (H.dst e.val)).trans (B.after_origin D e.val false)
  label e := (B.after_label D e.val).symm
  dart s := by
    change (B.afterEdge D ((B.edgeMatching D).forest.terminal (H.dart s).1).val,(H.dart s).2) =
      G.dart (B.afterVisit C s)
    have edges : ∀ p : B.FoldMatch D,
        B.afterEdge D ((B.edgeMatching D).forest.child p) = B.afterEdge D ((B.edgeMatching D).forest.parent p) :=
      B.same_edge_image D
    rw [(B.edgeMatching D).forest.map_terminal (B.afterEdge D) edges]
    exact (congrArg (fun e : Lit B.graph.E' => (B.projection.edgeMap e.1,e.2)) (D.dart s)).trans
      (B.projection.dart (C.visitMap s))
  folded := by
    constructor
    · intro e f label site
      exact B.roots_same D true label site
    · intro e f label site
      exact B.roots_same D false label site

theorem foldedVertex (v : H.V) :
    (B.foldedCover D).vertexMap ((B.liftedFold D).projection.vertexMap v) =
      B.projection.vertexMap (C.vertexMap v) :=
  (B.vertexMatching D).forest.map_terminal (B.afterVertex C) (B.same_vertex_image D) v

theorem foldedEdge (e : H.E') :
    (B.foldedImmersion D).edgeMap ((B.liftedFold D).projection.edgeMap e) =
      B.projection.edgeMap (D.edgeMap e) :=
  (B.edgeMatching D).forest.map_terminal (B.afterEdge D) (B.same_edge_image D) e

theorem foldedVisit (s : H.Visit) :
    (B.foldedCover D).visitMap ((B.liftedFold D).projection.visitMap s) =
      B.projection.visitMap (C.visitMap s) := rfl

end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.TurnPartition

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.TurnPartition.foldedImmersion
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.TurnPartition.foldedEdge

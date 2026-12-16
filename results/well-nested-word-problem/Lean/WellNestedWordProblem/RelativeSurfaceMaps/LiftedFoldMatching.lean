import WellNestedWordProblem.RelativeSurfaceMaps.AttachmentMatching
import WellNestedWordProblem.RelativeSurfaceMaps.VisitImmersion
import WellNestedWordProblem.RelativeSurfaceMaps.PeripheralUnfold

/-! The two copies of an unfolded edge have distinct split ends and
a common opposite end. In an immersed graph the pairs that must be
folded above them form matchings on both edges and split vertices. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.VisitCover.Immersion

open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E : Type} {w : Multiword I E} {H G : PeripheralGraph w} {d : ℕ}
variable {C : VisitCover H G d} (D : C.Immersion)

theorem origin (e : H.E') (b : Bool) :
    C.vertexMap (initialEnd H.src H.dst (e,b)) =
      initialEnd G.src G.dst (D.edgeMap e,b) := by
  cases b
  · exact D.target e
  · exact D.source e

theorem edge_eq_at (b : Bool) {e f : H.E'} (label : D.edgeMap e = D.edgeMap f)
    (site : initialEnd H.src H.dst (e,b) = initialEnd H.src H.dst (f,b)) : e = f := by
  cases b
  · exact D.folded.incoming e f label site
  · exact D.folded.outgoing e f label site

end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.VisitCover.Immersion

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.TurnPartition

open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E : Type} {w : Multiword I E} {H G : PeripheralGraph w} {d : ℕ}
variable {a : Lit G.E'} (B : TurnPartition G a) {C : VisitCover H B.graph d} (D : C.Immersion)

/-- A pair of edges above the two copies, with the same opposite end
in the graph being folded. -/
@[ext] structure FoldMatch where
  newEdge : H.E'
  oldEdge : H.E'
  newLabel : D.edgeMap newEdge = none
  oldLabel : D.edgeMap oldEdge = some a.1
  shared : initialEnd H.src H.dst (newEdge,!a.2) = initialEnd H.src H.dst (oldEdge,!a.2)

theorem new_origin {e : H.E'} (h : D.edgeMap e = none) :
    C.vertexMap (initialEnd H.src H.dst (e,a.2)) = none :=
  (D.origin e a.2).trans ((congrArg (fun f : B.graph.E' => initialEnd B.graph.src B.graph.dst (f,a.2)) h).trans
    B.fold_ends.1)

theorem old_origin {e : H.E'} (h : D.edgeMap e = some a.1) :
    C.vertexMap (initialEnd H.src H.dst (e,a.2)) = some (G.splitSite a) :=
  (D.origin e a.2).trans ((congrArg (fun f : B.graph.E' => initialEnd B.graph.src B.graph.dst (f,a.2)) h).trans
    B.fold_ends.2.1)

theorem shared_origin {e f : H.E'} (he : D.edgeMap e = none) (hf : D.edgeMap f = some a.1) :
    C.vertexMap (initialEnd H.src H.dst (e,!a.2)) =
      C.vertexMap (initialEnd H.src H.dst (f,!a.2)) := by
  rw [D.origin e,D.origin f,he,hf]
  exact B.fold_ends.2.2

def edgeMatching : AttachmentMatching (B.FoldMatch D) H.E' where
  child := FoldMatch.newEdge
  parent := FoldMatch.oldEdge
  child_injective := by
    intro p q same
    apply FoldMatch.ext same
    exact D.edge_eq_at (!a.2) (p.oldLabel.trans q.oldLabel.symm)
      (p.shared.symm.trans ((congrArg (fun e => initialEnd H.src H.dst (e,!a.2)) same).trans q.shared))
  parent_injective := by
    intro p q same
    apply FoldMatch.ext _ same
    exact D.edge_eq_at (!a.2) (p.newLabel.trans q.newLabel.symm)
      (p.shared.trans ((congrArg (fun e => initialEnd H.src H.dst (e,!a.2)) same).trans q.shared.symm))
  disjoint p q eq := by
    have hit := p.newLabel.symm.trans ((congrArg D.edgeMap eq).trans q.oldLabel)
    cases hit

def vertexMatching : AttachmentMatching (B.FoldMatch D) H.V where
  child p := initialEnd H.src H.dst (p.newEdge,a.2)
  parent p := initialEnd H.src H.dst (p.oldEdge,a.2)
  child_injective p q same := (B.edgeMatching D).child_injective
    (D.edge_eq_at a.2 (p.newLabel.trans q.newLabel.symm) same)
  parent_injective p q same := (B.edgeMatching D).parent_injective
    (D.edge_eq_at a.2 (p.oldLabel.trans q.oldLabel.symm) same)
  disjoint p q eq := by
    have hit := (B.new_origin D p.newLabel).symm.trans
      ((congrArg C.vertexMap eq).trans (B.old_origin D q.oldLabel))
    cases hit

private theorem forgetEdge_cases {e f : Option G.E'} (same : forgetEdge a e = forgetEdge a f) :
    e = f ∨ (e = none ∧ f = some a.1) ∨ (e = some a.1 ∧ f = none) := by
  rcases e with _|e <;> rcases f with _|f
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨rfl,congrArg some same.symm⟩)
  · exact Or.inr (Or.inr ⟨congrArg some same,rfl⟩)
  · exact Or.inl (congrArg some same)

theorem vertex_terminal_same_site {u v : H.V}
    (joined : (B.vertexMatching D).forest.terminal u = (B.vertexMatching D).forest.terminal v)
    (site : C.vertexMap u = C.vertexMap v) : u = v :=
  (B.vertexMatching D).terminal_inj_on_fiber C.vertexMap (fun p eq => by
    have hit := (B.new_origin D p.newLabel).symm.trans (eq.trans (B.old_origin D p.oldLabel))
    cases hit) joined site

private theorem fold_pair_at {e f : H.E'} (he : D.edgeMap e = none) (hf : D.edgeMap f = some a.1) (b : Bool)
    (joined : (B.vertexMatching D).forest.terminal (initialEnd H.src H.dst (e,b)) =
      (B.vertexMatching D).forest.terminal (initialEnd H.src H.dst (f,b))) :
    (B.edgeMatching D).forest.terminal e = (B.edgeMatching D).forest.terminal f := by
  by_cases side : b = a.2
  · subst b
    rcases (B.vertexMatching D).terminal_cases joined with same | ⟨p,⟨left,right⟩|⟨left,right⟩⟩
    · have hit := (B.new_origin D he).symm.trans ((congrArg C.vertexMap same).trans (B.old_origin D hf))
      cases hit
    · have first := D.edge_eq_at a.2 (he.trans p.newLabel.symm) left
      have second := D.edge_eq_at a.2 (hf.trans p.oldLabel.symm) right
      exact ((congrArg (B.edgeMatching D).forest.terminal first).trans
        ((B.edgeMatching D).forest.terminal_child p)).trans ((congrArg (B.edgeMatching D).forest.terminal second).symm)
    · have hit := (B.new_origin D he).symm.trans ((congrArg C.vertexMap left).trans (B.old_origin D p.oldLabel))
      cases hit
  · have orient : b = !a.2 := by
      cases b <;> cases aa : a.2 <;> simp_all
    subst b
    have same := B.vertex_terminal_same_site D joined (B.shared_origin D he hf)
    exact (B.edgeMatching D).forest.terminal_child (⟨e,f,he,hf,same⟩ : B.FoldMatch D)

/-- The edge quotient resolves every remaining collision over the
folded base, including when the base edge was a loop. -/
theorem fold_collision {e f : H.E'} (b : Bool)
    (label : forgetEdge a (D.edgeMap e) = forgetEdge a (D.edgeMap f))
    (joined : (B.vertexMatching D).forest.terminal (initialEnd H.src H.dst (e,b)) =
      (B.vertexMatching D).forest.terminal (initialEnd H.src H.dst (f,b))) :
    (B.edgeMatching D).forest.terminal e = (B.edgeMatching D).forest.terminal f := by
  rcases forgetEdge_cases label with equal | ⟨he,hf⟩ | ⟨he,hf⟩
  · have site := (D.origin e b).trans ((congrArg
      (fun z : B.graph.E' => initialEnd B.graph.src B.graph.dst (z,b)) equal).trans (D.origin f b).symm)
    have old := B.vertex_terminal_same_site D joined site
    exact congrArg (B.edgeMatching D).forest.terminal (D.edge_eq_at b equal old)
  · exact B.fold_pair_at D he hf b joined
  · exact (B.fold_pair_at D hf he b joined.symm).symm

end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.TurnPartition

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.TurnPartition.vertexMatching
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.TurnPartition.fold_collision

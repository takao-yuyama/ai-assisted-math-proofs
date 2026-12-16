import WellNestedWordProblem.RelativeSurfaceMaps.AttachmentQuotient
import WellNestedWordProblem.RelativeSurfaceMaps.PeripheralUnfoldCut

/-! Simultaneous identification of edges and vertices, retaining the
individual peripheral visits. The same index set counts the two kinds
of identifications in a rank-preserving fold. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E : Type} {w : Multiword I E}

/-- Edge identifications, their induced vertex identifications and
the conditions for their common quotient to be a peripheral graph. -/
structure FoldPairs (H : PeripheralGraph w) (X : Type) where
  vertices : AttachmentForest X H.V
  edges : AttachmentForest X H.E'
  source : ∀ x, vertices.terminal (H.src (edges.child x)) = vertices.terminal (H.src (edges.parent x))
  target : ∀ x, vertices.terminal (H.dst (edges.child x)) = vertices.terminal (H.dst (edges.parent x))
  label : ∀ x, H.label (edges.child x) = H.label (edges.parent x)
  separated : vertices.SeparatesVisits (G := H)

namespace FoldPairs

variable {H : PeripheralGraph w} {X : Type} (F : FoldPairs H X)

noncomputable def src (e : F.edges.Root) : F.vertices.Root := F.vertices.terminal (H.src e.val)
noncomputable def dst (e : F.edges.Root) : F.vertices.Root := F.vertices.terminal (H.dst e.val)
noncomputable def dartMap (a : Lit H.E') : Lit F.edges.Root := (F.edges.terminal a.1,a.2)

theorem source_terminal (e : H.E') :
    F.src (F.edges.terminal e) = F.vertices.terminal (H.src e) :=
  F.edges.map_terminal (F.vertices.terminal ∘ H.src) F.source e

theorem target_terminal (e : H.E') :
    F.dst (F.edges.terminal e) = F.vertices.terminal (H.dst e) :=
  F.edges.map_terminal (F.vertices.terminal ∘ H.dst) F.target e

theorem origin (a : Lit H.E') :
    initialEnd F.src F.dst (F.dartMap a) = F.vertices.terminal (initialEnd H.src H.dst a) := by
  rcases a with ⟨e,b⟩
  cases b
  · exact F.target_terminal e
  · exact F.source_terminal e

/-- Form the physical graph quotient with unchanged visits and
peripheral phases. -/
noncomputable def graph : PeripheralGraph w where
  V := F.vertices.Root
  E' := F.edges.Root
  Visit := H.Visit
  src := F.src
  dst := F.dst
  label e := H.label e.val
  next := H.next
  dart s := F.dartMap (H.dart s)
  phase := H.phase
  step s := by
    have rev : flip (F.dartMap (H.dart s)) = F.dartMap (flip (H.dart s)) := rfl
    rw [rev,F.origin,F.origin,H.step]
  phase_next := H.phase_next
  dart_label s := by
    change (H.label (F.edges.terminal (H.dart s).1).val,(H.dart s).2) = cyclicDir w (H.phase s)
    rw [F.edges.map_terminal H.label F.label]
    exact H.dart_label s
  separated := by
    intro s t site phase
    exact F.separated (((F.origin (H.dart s)).symm.trans site).trans (F.origin (H.dart t))) phase

noncomputable def projection : Projection H F.graph where
  vertexMap := F.vertices.terminal
  edgeMap := F.edges.terminal
  visitMap := Equiv.refl _
  source e := (F.source_terminal e).symm
  target e := (F.target_terminal e).symm
  label e := F.edges.map_terminal H.label F.label e
  next _ := rfl
  dart _ := rfl
  phase _ := rfl

theorem graph_vertex (s : H.Visit) : F.graph.vertex s = F.vertices.terminal (H.vertex s) :=
  F.origin (H.dart s)

theorem graph_defect : F.graph.eulerDefect = H.eulerDefect := by
  have edges : (Nat.card F.edges.Root : ℤ) + Nat.card X = Nat.card H.E' := by
    exact_mod_cast F.edges.card_root_add
  have vertices : (Nat.card F.vertices.Root : ℤ) + Nat.card X = Nat.card H.V := by
    exact_mod_cast F.vertices.card_root_add
  change (Nat.card F.edges.Root : ℤ) - Nat.card F.vertices.Root = (Nat.card H.E' : ℤ) - Nat.card H.V
  omega

/-- Traversing every edge remains true after a simultaneous fold. -/
theorem graph_edgesRead (read : H.EdgesRead) : F.graph.EdgesRead := by
  intro e
  change F.edges.Root at e
  obtain ⟨s,placed⟩ := read e.val
  exact ⟨s,(congrArg F.edges.terminal placed).trans (F.edges.terminal_root e)⟩

end FoldPairs
end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.FoldPairs.graph_defect

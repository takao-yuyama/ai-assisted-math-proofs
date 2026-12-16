import WellNestedWordProblem.RelativeSurfaceMaps.BipartiteWalkExit
import WellNestedWordProblem.RelativeSurfaceMaps.ElementaryOrigami
import WellNestedWordProblem.RelativeSurfaceMaps.OrigamiLocalPaths

/-! The two sides of the split open class in an unfolded origami. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.EssentialFold

open SimpleGraph WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E : Type} {w : Multiword I E} {H : PeripheralGraph w}
variable (F : EssentialFold H) (sep : F.vertices.SeparatesVisits (G := H))

noncomputable abbrev foldedGraph := (F.fold sep).graph

noncomputable abbrev foldProjection : Projection H (F.foldedGraph sep) := (F.fold sep).projection

noncomputable abbrev forwardImage : Lit (F.foldedGraph sep).E' := (F.foldProjection sep).dartMap F.first
noncomputable abbrev reverseImage : Lit (F.foldedGraph sep).E' := (F.foldProjection sep).dartMap (flip F.first)
noncomputable abbrev mergedVertex : (F.foldedGraph sep).V := (F.foldProjection sep).vertexMap F.firstTerminal

theorem folded_vertices_eq_iff (u v : H.V) :
    (F.foldProjection sep).vertexMap u = (F.foldProjection sep).vertexMap v ↔
      u = v ∨ (u = F.firstTerminal ∧ v = F.secondTerminal) ∨
        (u = F.secondTerminal ∧ v = F.firstTerminal) :=
  F.origamiStep.vertices_eq_iff F.elementary_essential u v

theorem folded_darts_surjective : Function.Surjective (F.foldProjection sep).dartMap :=
  F.origamiStep.dart_surjective F.elementary_essential (F.elementary_separates sep)

theorem folded_forward_second : (F.foldProjection sep).dartMap F.second = F.forwardImage sep := F.keys_pair.symm
theorem folded_reverse_second : (F.foldProjection sep).dartMap (flip F.second) = F.reverseImage sep := F.keys_flip_pair.symm
theorem folded_terminal_second : (F.foldProjection sep).vertexMap F.secondTerminal = F.mergedVertex sep :=
  (F.vertices.terminal_child ()).symm

theorem forward_ne_reverse : F.forwardImage sep ≠ F.reverseImage sep := by
  intro h
  have sign := congrArg (fun a : Lit (F.foldedGraph sep).E' => a.2) h
  change F.first.2 = !F.first.2 at sign
  cases hsign : F.first.2 <;> simp [hsign] at sign

/-- The source vertex chosen by one of the two sides of the fold. -/
def sideVertex (side : Bool) : H.V := if side then F.secondTerminal else F.firstTerminal

noncomputable def vertexSide (u : H.V) : Bool := by
  classical
  exact if u = F.firstTerminal then false else true

@[simp] theorem vertexSide_first : F.vertexSide F.firstTerminal = false := by
  simp [vertexSide]

@[simp] theorem vertexSide_second : F.vertexSide F.secondTerminal = true := by
  simp [vertexSide, F.distinctTerminals.symm]

theorem vertexSide_recovers {u : H.V} (merged : (F.foldProjection sep).vertexMap u = F.mergedVertex sep) :
    initialEnd H.src H.dst (flip F.first) = u ∨ initialEnd H.src H.dst (flip F.second) = u := by
  rcases (F.folded_vertices_eq_iff sep u F.firstTerminal).mp merged with h | ⟨h,_⟩ | ⟨h,_⟩
  · exact Or.inl h.symm
  · exact Or.inl h.symm
  · exact Or.inr h.symm

theorem sideVertex_vertexSide {u : H.V} (merged : (F.foldProjection sep).vertexMap u = F.mergedVertex sep) :
    F.sideVertex (F.vertexSide u) = u := by
  rcases F.vertexSide_recovers sep merged with left | right
  · change F.firstTerminal = u at left
    rw [← left, F.vertexSide_first]
    rfl
  · change F.secondTerminal = u at right
    rw [← right, F.vertexSide_second]
    rfl

theorem dartLabel_image (d : Lit H.E') : (F.foldedGraph sep).dartLabel ((F.foldProjection sep).dartMap d) = H.dartLabel d :=
  Prod.ext ((F.foldProjection sep).label d.1) rfl

variable (A : Origami (F.foldedGraph sep))

theorem reverse_origins :
    initialEnd (F.foldedGraph sep).src (F.foldedGraph sep).dst (F.reverseImage sep) = F.mergedVertex sep :=
  ((F.foldProjection sep).origin (flip F.first)).symm

/-- Any dart in the exceptional open class can approach the folded
vertex without crossing the reverse dart. -/
theorem reverseClass_reachable (essential : A.Essential) {d : Lit H.E'}
    (same : A.openClass ((F.foldProjection sep).dartMap d) = A.openClass (F.reverseImage sep)) :
    (A.vertexIncidence.without (F.reverseImage sep)).graph.Reachable
      (.inl (F.mergedVertex sep)) (A.VertexNode ((F.foldProjection sep).dartMap d)) := by
  rw [← F.reverse_origins sep]
  exact ConnectedComponent.exact (essential.local_consistency (F.reverseImage sep) _ _
    (A.openSetoid.iseqv.refl _) (Quotient.exact same.symm))

/-- A route specifies how to approach the selected side after the fold
has been reversed. The tail of a nonempty route avoids the merged vertex. -/
inductive SideRoute (d : Lit H.E') (side : Bool) : Type
  | atVertex : initialEnd H.src H.dst d = F.sideVertex side → SideRoute d side
  | via (port : Lit H.E') (kept : (F.foldProjection sep).dartMap port ≠ F.reverseImage sep)
      (site : initialEnd H.src H.dst port = F.sideVertex side)
      (tail : (A.vertexIncidence.without (F.reverseImage sep)).graph.Walk
        (.inr (A.closedClass ((F.foldProjection sep).dartMap port))) (A.VertexNode ((F.foldProjection sep).dartMap d)))
      (avoids : Sum.inl (F.mergedVertex sep) ∉ tail.support) : SideRoute d side

noncomputable def sideRoute (essential : A.Essential) (d : Lit H.E')
    (same : A.openClass ((F.foldProjection sep).dartMap d) = A.openClass (F.reverseImage sep)) :
    Σ side : Bool, F.SideRoute sep A d side := by
  classical
  by_cases atMerge : (F.foldProjection sep).vertexMap (initialEnd H.src H.dst d) = F.mergedVertex sep
  · exact ⟨F.vertexSide (initialEnd H.src H.dst d),
      .atVertex (F.sideVertex_vertexSide sep atMerge).symm⟩
  · have other : A.VertexNode ((F.foldProjection sep).dartMap d) ≠ Sum.inl (F.mergedVertex sep) :=
      fun h => atMerge (((F.foldProjection sep).origin d).trans (Sum.inl.inj h))
    let exit := Classical.choice (A.vertexIncidence.exists_exitPath (F.reverseImage sep)
      (F.reverseClass_reachable sep A essential same) other)
    let port := Classical.choose (F.folded_darts_surjective sep exit.port)
    have image : (F.foldProjection sep).dartMap port = exit.port :=
      Classical.choose_spec (F.folded_darts_surjective sep exit.port)
    have atPort : (F.foldProjection sep).vertexMap (initialEnd H.src H.dst port) = F.mergedVertex sep :=
      ((F.foldProjection sep).origin port).trans ((congrArg (initialEnd (F.foldedGraph sep).src (F.foldedGraph sep).dst) image).trans exit.based)
    have right : (Sum.inr (A.closedClass exit.port) : (F.foldedGraph sep).V ⊕ A.Closed) =
        Sum.inr (A.closedClass ((F.foldProjection sep).dartMap port)) :=
      congrArg (Sum.inr ∘ A.closedClass) image.symm
    refine ⟨F.vertexSide (initialEnd H.src H.dst port), .via port
      (fun h => exit.kept (image.symm.trans h)) (F.sideVertex_vertexSide sep atPort).symm
      (exit.tail.copy right rfl) ?_⟩
    intro mem
    exact exit.avoids (Walk.support_copy exit.tail right rfl ▸ mem)

noncomputable abbrev dartSide (essential : A.Essential) (d : Lit H.E')
    (same : A.openClass ((F.foldProjection sep).dartMap d) = A.openClass (F.reverseImage sep)) : Bool :=
  (F.sideRoute sep A essential d same).1

theorem dartSide_at_vertex (essential : A.Essential) (d : Lit H.E')
    (same : A.openClass ((F.foldProjection sep).dartMap d) = A.openClass (F.reverseImage sep))
    (atMerge : (F.foldProjection sep).vertexMap (initialEnd H.src H.dst d) = F.mergedVertex sep) :
    F.dartSide sep A essential d same = F.vertexSide (initialEnd H.src H.dst d) := by
  classical
  simp only [dartSide, sideRoute, dite_eq_left atMerge]

theorem dartSide_reverse_first (essential : A.Essential) :
    F.dartSide sep A essential (flip F.first) rfl = false :=
  (F.dartSide_at_vertex sep A essential (flip F.first) rfl rfl).trans F.vertexSide_first

theorem dartSide_reverse_second (essential : A.Essential) :
    F.dartSide sep A essential (flip F.second) (congrArg A.openClass (F.folded_reverse_second sep)) = true :=
  (F.dartSide_at_vertex sep A essential (flip F.second) _ (F.folded_terminal_second sep)).trans
    F.vertexSide_second

end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.EssentialFold

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.EssentialFold.sideRoute
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.EssentialFold.dartSide_reverse_second

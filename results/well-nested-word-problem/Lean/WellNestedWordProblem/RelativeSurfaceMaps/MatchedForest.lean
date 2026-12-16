import WellNestedWordProblem.RelativeSurfaceMaps.RetainedEdges
import WNBassPortPairing

/-! Realize a partial matching of copies of the quotient graph as a
forest above the actual Bass--Serre tree. Both orbit counts refer to
the retained graph in the finite permutation cover. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies

open Function MullerSchupp.GroupTree WNPlane WellNestedWordProblem.BassSerre
attribute [local instance] WNPlane.projectInstance

noncomputable section

variable {G V : Type} [Group G] {t : Rooted V} {a : Action G V t}

/-- Each edge copy uses one vertex copy at each end. Injectivity
means that a vertex copy uses each incidence at most once. -/
structure PartialMatching (d : Domain a) where
  VertexCopy : Orbit a → Type
  EdgeCopy : EdgeClass a → Type
  left : ∀ q, EdgeCopy q → VertexCopy (sourceOrbit d q)
  right : ∀ q, EdgeCopy q → VertexCopy (targetOrbit d q)
  left_injective : ∀ q, Injective (left q)
  right_injective : ∀ q, Injective (right q)

variable {d : Domain a} {M : PartialMatching d}

/-- A realization of the partial matching in a finite sheet action. -/
structure Placement (M : PartialMatching d) where
  Sheet : Type
  [finite : Finite Sheet]
  action : G →* Equiv.Perm Sheet
  frame : V → Equiv.Perm Sheet
  mark : ∀ q, M.VertexCopy q → Sheet
  unique : ∀ q, Injective (mark q)
  move : ∀ g v, action g * frame v = frame (a.act g v)
  fixed : ∀ (v : V) g, a.act g v = v → action g = 1
  glued : ∀ (q : EdgeClass a) (i : M.EdgeCopy q),
    frame (representative d q).src (mark _ (M.left q i)) =
      frame (representative d q).dst (mark _ (M.right q i))

attribute [instance] Placement.finite

theorem placement_exists [Finite (Orbit a)] [∀ q, Finite (M.VertexCopy q)]
    (no : NoInversion a) : Nonempty (Placement M) := by
  obtain ⟨S, finite, action, frame, mark, unique, move, fixed, glued⟩ :=
    tree_sheet_cover d no M.VertexCopy M.EdgeCopy M.left M.right M.left_injective M.right_injective
  let _ := finite
  exact ⟨⟨S, action, frame, mark, unique, move, fixed, glued⟩⟩

namespace Placement

variable (B : Placement M)

abbrev sheetAction : MulAction G B.Sheet := MulAction.compHom B.Sheet B.action

theorem frame_move (g : G) (v : V) (s : B.Sheet) :
    letI := vertexMulAction a
    letI := B.sheetAction
    g • B.frame v s = B.frame (g • v) s :=
  congrArg (fun x : Equiv.Perm B.Sheet => x s) (B.move g v)

theorem sheet_fixed (v : V) (g : G) (fix : a.act g v = v) :
    letI := B.sheetAction
    ∀ s : B.Sheet, g • s = s := by
  letI := B.sheetAction
  intro s
  change B.action g s = s
  rw [B.fixed v g fix]
  rfl

abbrev vertexMark :
    letI := vertexMulAction a
    ∀ q : MulAction.orbitRel.Quotient G V, M.VertexCopy (vertexClasses a q) → B.Sheet :=
  fun q => B.mark (vertexClasses a q)

abbrev keep :
    letI := vertexMulAction a
    MulAction.orbitRel.Quotient G V → Set B.Sheet := fun q => Set.range (B.vertexMark q)

abbrev Vertices : Type :=
  letI := vertexMulAction a
  retained (G := G) B.frame B.keep

@[instance_reducible] def vertexAction : MulAction G B.Vertices :=
  letI := vertexMulAction a
  letI := B.sheetAction
  retainedAction B.frame B.frame_move B.keep

def vertexCopy (v : V) (i : M.VertexCopy (orbitOf a v)) : B.Vertices := by
  letI := vertexMulAction a
  refine ⟨(B.frame v (B.mark _ i), v), ?_⟩
  change (B.frame v).symm (B.frame v (B.mark _ i)) ∈ Set.range (B.mark (orbitOf a v))
  rw [Equiv.symm_apply_apply]
  exact ⟨i, rfl⟩

def vertexOrbits :
    letI := B.vertexAction
    (Σ q, M.VertexCopy q) ≃ MulAction.orbitRel.Quotient G B.Vertices := by
  letI := vertexMulAction a
  letI := B.sheetAction
  let e := vertexClasses a
  let lift : (Σ q, M.VertexCopy q) ≃ (Σ q : MulAction.orbitRel.Quotient G V, M.VertexCopy (e q)) :=
    (Equiv.sigmaCongrLeft (β := M.VertexCopy) e).symm
  exact lift.trans (retainedVertexOrbits B.frame B.frame_move _ B.vertexMark (fun q => B.unique (e q)))

abbrev edgeSheet (q : EdgeClass a) (i : M.EdgeCopy q) : B.Sheet :=
  B.frame (representative d q).src (B.mark _ (M.left q i))

theorem edgeSheet_injective (q : EdgeClass a) : Injective (B.edgeSheet q) :=
  (B.frame (representative d q).src).injective.comp ((B.unique _).comp (M.left_injective q))

abbrev allowed (q : EdgeClass a) : Set B.Sheet := Set.range (B.edgeSheet q)

local notation "Tree" => WellNestedWordProblem.Geometry.TreeSplitting.graph t

private theorem tree_preserves :
    letI := vertexMulAction a
    WNPlane.TreeAction.Preserves G Tree := fun g _ _ h => a.edge g h

abbrev lifted (s : B.Sheet) : SimpleGraph V :=
  letI := vertexMulAction a
  letI := B.sheetAction
  liftedSubgraph (G := G)
    (fun q => (representative d q).src) (fun q => (representative d q).dst) B.allowed
    Tree (tree_preserves (a := a)) (fun q => (representative d q).edge) s

abbrev forest : SimpleGraph B.Vertices :=
  letI := vertexMulAction a
  retainedGraph (G := G) B.frame B.keep B.lifted

theorem lifted_move (g : G) (s : B.Sheet) {x y : V} (h : (B.lifted s).Adj x y) :
    (B.lifted (B.action g s)).Adj (a.act g x) (a.act g y) := by
  letI := vertexMulAction a
  letI := B.sheetAction
  exact h.imp (fun q => transports_lift _ _ _ q g) (fun q => transports_lift _ _ _ q g)

theorem lifted_le (s : B.Sheet) : B.lifted s ≤ Tree := by
  letI := vertexMulAction a
  letI := B.sheetAction
  rintro x y (h | h)
  · exact contained_lift _ _ _ Tree (tree_preserves (a := a)) (fun q => (representative d q).edge) h
  · exact (contained_lift _ _ _ Tree (tree_preserves (a := a)) (fun q => (representative d q).edge) h).symm

theorem forest_preserves :
    letI := B.vertexAction
    WNPlane.TreeAction.Preserves G B.forest := by
  letI := vertexMulAction a
  letI := B.sheetAction
  exact preserves_retained B.frame B.frame_move B.keep B.lifted B.lifted_move

theorem retained_edge_ends :
    letI := vertexMulAction a
    letI := B.sheetAction
    ∀ (e : RetainedEdge (G := G) (fun q => (representative d q).src)
        (fun q => (representative d q).dst) B.allowed),
      (e.val.1, e.val.2.1) ∈ retained (G := G) B.frame B.keep ∧
      (e.val.1, e.val.2.2) ∈ retained (G := G) B.frame B.keep := by
  letI := vertexMulAction a
  letI := B.sheetAction
  rintro ⟨⟨s, x, y⟩, q, g, u, ⟨i, rfl⟩, hs, hx, hy⟩
  change g • B.edgeSheet q i = s at hs
  change g • (representative d q).src = x at hx
  change g • (representative d q).dst = y at hy
  have left : (B.edgeSheet q i, (representative d q).src) ∈ retained (G := G) B.frame B.keep :=
    (B.vertexCopy _ (M.left q i)).property
  have right : (B.edgeSheet q i, (representative d q).dst) ∈ retained (G := G) B.frame B.keep := by
    change (B.frame _ (B.mark _ (M.left q i)), (representative d q).dst) ∈ retained (G := G) B.frame B.keep
    rw [B.glued]
    exact (B.vertexCopy _ (M.right q i)).property
  change (s, x) ∈ retained (G := G) B.frame B.keep ∧ (s, y) ∈ retained (G := G) B.frame B.keep
  exact ⟨by rw [← hs, ← hx]; exact retained_smul B.frame B.frame_move B.keep g left,
    by rw [← hs, ← hy]; exact retained_smul B.frame B.frame_move B.keep g right⟩

/-- The component stabilizers see exactly the retained vertex groups
and have finitely many vertex orbits. -/
theorem component_groups [Finite (Orbit a)] [∀ q, Finite (M.VertexCopy q)] :
    letI := B.vertexAction
    letI := partAction B.forest B.forest_preserves
    ∀ c : B.forest.ConnectedComponent, c.toSimpleGraph.IsTree ∧
      let K := MulAction.stabilizer G c
      ∃ inst : MulAction K c, let _ := inst
        Finite (MulAction.orbitRel.Quotient K c) ∧
        WNPlane.TreeAction.Preserves K c.toSimpleGraph ∧
        (∀ v : c, (MulAction.stabilizer K v).map K.subtype =
          (letI := vertexMulAction a; MulAction.stabilizer G v.val.val.2)) ∧
        ∀ v : c, K ≤ (letI := B.sheetAction; MulAction.stabilizer G v.val.val.1) := by
  letI := vertexMulAction a
  letI := B.sheetAction
  have finite : letI := B.vertexAction; Finite (MulAction.orbitRel.Quotient G B.Vertices) :=
    Finite.of_surjective B.vertexOrbits B.vertexOrbits.surjective
  exact retained_component_groups B.frame B.frame_move B.keep B.lifted Tree
    (WellNestedWordProblem.Geometry.TreeSplitting.is_tree t) B.lifted_le B.lifted_move B.sheet_fixed finite

end Placement

end

end WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies

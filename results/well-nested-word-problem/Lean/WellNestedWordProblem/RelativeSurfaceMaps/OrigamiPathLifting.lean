import WellNestedWordProblem.RelativeSurfaceMaps.OrigamiLocalPaths

/-! Transporting a path in the edge incidence graph into the vertex forest. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.BipartiteIncidence

open SimpleGraph

variable {L R D : Type} (B : BipartiteIncidence L R D)

theorem from_left {l : L} {v : L ⊕ R} (step : B.graph.Adj (.inl l) v) :
    ∃ d, B.left d = l ∧ Sum.inr (B.right d) = v := by
  obtain ⟨_, d, ⟨one, two⟩ | ⟨_, two⟩⟩ := step
  · exact ⟨d, Sum.inl.inj one, two⟩
  · exact (Sum.inr_ne_inl two).elim

theorem from_right {r : R} {v : L ⊕ R} (step : B.graph.Adj (.inr r) v) :
    ∃ d, B.right d = r ∧ Sum.inl (B.left d) = v := by
  obtain ⟨_, d, ⟨one, _⟩ | ⟨one, two⟩⟩ := step
  · exact (Sum.inl_ne_inr one).elim
  · exact ⟨d, Sum.inr.inj two, one⟩

end WellNestedWordProblem.RelativeSurfaceMaps.BipartiteIncidence

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami

open SimpleGraph WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E : Type} {w : Multiword I E} {H : PeripheralGraph w} (A : Origami H)

private theorem cons_chain {X : Type} {x : X} {l : List X} (chain : l.IsChain (· ≠ ·))
    (different : l.head? ≠ some x) : (x :: l).IsChain (· ≠ ·) :=
  chain.cons (fun _ hy eq => different (eq ▸ hy))

/-- An edge path between two open nodes gives a vertex path between
the chosen origins. For a dart of the first open class, it can begin
with that dart only if the original edge path began with it. -/
private theorem realizeEdgePath (essential : A.Essential) {x y : A.Open} (fuel : ℕ)
    (p : A.edgeIncidence.graph.Walk (.inl x) (.inl y)) (bounded : p.length ≤ fuel) (simple : p.IsPath)
    {u v : Lit H.E'} (start : A.openClass u = x) (stop : A.openClass v = y) :
    ∃ q : A.vertexIncidence.graph.Walk (A.VertexNode u) (A.VertexNode v),
      q.IsPath ∧ (p.edges ≠ [] → q.edges ≠ []) ∧
        ∀ e, A.openClass e = x →
          p.edges.head? ≠ some (A.edgeIncidence.physicalEdge e) →
          q.edges.head? ≠ some (A.vertexIncidence.physicalEdge e) := by
  classical
  cases p with
  | nil =>
    have same : A.openSetoid.r u v := Quotient.exact (start.trans stop.symm)
    let q := A.openPath essential.local_consistency same
    refine ⟨q.val, q.property, (fun h => (h rfl).elim), ?_⟩
    intro e here _ head
    exact A.openPath_avoids essential same (Quotient.exact (here.trans start.symm))
      (List.mem_of_head? head)
  | cons one rest =>
    obtain ⟨a, ha, rfl⟩ := A.edgeIncidence.from_left one
    cases rest with
    | cons two suffix =>
      obtain ⟨b, hb, rfl⟩ := A.edgeIncidence.from_right two
      have leftEdge : s(Sum.inl x, Sum.inr (A.edgeIncidence.right a)) =
          A.edgeIncidence.physicalEdge a := by
        rw [BipartiteIncidence.physicalEdge, ha]
      have rightEdge : s(Sum.inr (A.edgeIncidence.right a), Sum.inl (A.edgeIncidence.left b)) =
          A.edgeIncidence.physicalEdge b := by
        rw [BipartiteIncidence.physicalEdge, hb]
        exact Sym2.eq_swap
      have edges : (Walk.cons one (.cons two suffix)).edges =
          A.edgeIncidence.physicalEdge a :: A.edgeIncidence.physicalEdge b :: suffix.edges := by
        rw [Walk.edges_cons, Walk.edges_cons, leftEdge, rightEdge]
      have distinct := Walk.edges_nodup_of_support_nodup ((Walk.isPath_def _).mp simple)
      rw [edges] at distinct
      have different : a ≠ b := by
        intro eq
        subst b
        exact (List.nodup_cons.mp distinct).1 (List.mem_cons_self ..)
      have suffixHead : suffix.edges.head? ≠ some (A.edgeIncidence.physicalEdge b) :=
        fun eq => (List.nodup_cons.mp (List.nodup_cons.mp distinct).2).1 (List.mem_of_head? eq)
      have lengthBound : suffix.length + 2 ≤ fuel := by
        simpa only [Walk.length_cons, Nat.add_assoc] using bounded
      have shorter : suffix.length ≤ fuel - 1 := by omega
      have positiveFuel : 0 < fuel := by omega
      obtain ⟨tail, tailSimple, _, tailHead⟩ :=
        realizeEdgePath essential (fuel - 1) suffix shorter simple.of_cons.of_cons
          (u := b) (v := v) rfl stop
      change A.openClass a = x at ha
      change A.closedClass b = A.closedClass a at hb
      have rel : A.openSetoid.r u a := Quotient.exact (start.trans ha.symm)
      let first := A.openPath essential.local_consistency rel
      have returning : A.vertexIncidence.graph.Adj
          (.inr (A.closedClass a)) (A.VertexNode b) := by
        rw [← hb]
        exact (A.vertexIncidence.edge_adj b).symm
      have backwardEdge : s(Sum.inr (A.closedClass a), A.VertexNode b) =
          A.vertexIncidence.physicalEdge b := by
        change s(Sum.inr (A.closedClass a), A.VertexNode b) =
          s(A.VertexNode b, Sum.inr (A.closedClass b))
        rw [hb]
        exact Sym2.eq_swap
      have leaving : A.vertexIncidence.graph.Adj
          (A.VertexNode a) (.inr (A.closedClass a)) := A.vertexIncidence.edge_adj a
      let q := first.val.append (.cons leaving (.cons returning tail))
      have qEdges : q.edges =
          first.val.edges ++ A.vertexIncidence.physicalEdge a ::
            A.vertexIncidence.physicalEdge b :: tail.edges := by
        change (first.val.append (.cons leaving (.cons returning tail))).edges = _
        simp only [Walk.edges_append, Walk.edges_cons, backwardEdge]
        rfl
      have noBacktrack : A.vertexIncidence.physicalEdge a ≠ A.vertexIncidence.physicalEdge b :=
        fun eq => different (A.vertexIncidence.physicalEdge_injective essential.vertexForest eq)
      have restChain : (A.vertexIncidence.physicalEdge a ::
          A.vertexIncidence.physicalEdge b :: tail.edges).IsChain (· ≠ ·) :=
        cons_chain (cons_chain (tailSimple.edges_nodup.isChain) (tailHead b rfl suffixHead))
          (fun eq => noBacktrack ((Option.some.inj eq).symm))
      refine ⟨q, ?_, ?_, ?_⟩
      · apply (essential.vertexForest.acyclic.isPath_iff_isChain q).mpr
        rw [qEdges]
        refine first.property.edges_nodup.isChain.append restChain ?_
        intro f hf k hk eq
        have entered : k = A.vertexIncidence.physicalEdge a := (Option.some.inj hk).symm
        rw [eq, entered] at hf
        exact A.openPath_avoids essential rel (Quotient.exact (ha.trans start.symm))
          (List.mem_of_getLast? hf)
      · intro _
        rw [qEdges]
        exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
      · intro e here before after
        rw [qEdges, List.head?_append] at after
        cases firstHead : first.val.edges.head? with
        | none =>
          have same : A.vertexIncidence.physicalEdge a = A.vertexIncidence.physicalEdge e :=
            Option.some.inj (by simpa only [firstHead, Option.none_or, List.head?_cons] using after)
          have dart := A.vertexIncidence.physicalEdge_injective essential.vertexForest same
          exact before (by rw [edges, dart]; rfl)
        | some f =>
          have same : f = A.vertexIncidence.physicalEdge e :=
            Option.some.inj (by simpa only [firstHead, Option.some_or] using after)
          exact A.openPath_avoids essential rel (Quotient.exact (here.trans start.symm))
            (List.mem_of_head? (firstHead.trans (congrArg some same)))
termination_by fuel
decreasing_by omega

/-- Darts with the same origin and quotient edge are already in the
same open class. This is the lifting property used to select a fold. -/
theorem open_of_same_origin (essential : A.Essential) {a b : Lit H.E'}
    (sameOrigin : initialEnd H.src H.dst a = initialEnd H.src H.dst b)
    (sameEdge : A.edgeComponent a = A.edgeComponent b) : A.openSetoid.r a b := by
  classical
  have reachable : A.edgeIncidence.graph.Reachable (.inl (A.openClass a)) (.inl (A.openClass b)) :=
    ConnectedComponent.exact sameEdge
  let p := reachable.some.toPath
  obtain ⟨q, simple, nonempty, _⟩ := A.realizeEdgePath essential p.val.length p.val le_rfl p.property
    (u := a) (v := b) rfl rfl
  have eq : A.VertexNode a = A.VertexNode b := congrArg Sum.inl sameOrigin
  have simpleLoop := (Walk.isPath_copy q rfl eq.symm).mpr simple
  have noEdges := Walk.edges_eq_nil.mpr (Walk.isPath_iff_nil.mp simpleLoop)
  rw [Walk.edges_copy] at noEdges
  exact Quotient.exact (Sum.inl.inj (Walk.Nil.eq (Walk.edges_eq_nil.mp (by
    by_contra nh
    exact nonempty nh noEdges))))

end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami.open_of_same_origin

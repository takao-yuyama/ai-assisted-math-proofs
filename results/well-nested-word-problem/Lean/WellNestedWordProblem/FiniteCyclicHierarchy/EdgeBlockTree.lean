import WellNestedWordProblem.FiniteCyclicHierarchy.EdgeBlocks

/-! The incidence graph of vertices and edge components is a tree.
A cochain on it pulls back along the two incidences of each original
edge. Its pullback is closed since each triangle has one edge component. -/

namespace WellNestedWordProblem.FiniteCyclicHierarchy.Complex

open SimpleGraph
variable {V : Type} (X : Complex V)

def edgeBlockGraph : SimpleGraph (V ⊕ X.EdgeBlock) where
  Adj
  | .inl x, .inr b => X.Incident b x
  | .inr b, .inl x => X.Incident b x
  | _, _ => False
  symm := ⟨by rintro (x|b) (y|d) <;> exact id⟩
  loopless := ⟨by rintro (x|b) <;> exact id⟩

theorem edgeBlockGraph_preconnected (conn : X.graph.Preconnected) : X.edgeBlockGraph.Preconnected := by
  have join (x y : V) : X.edgeBlockGraph.Reachable (.inl x) (.inl y) := by
    obtain ⟨p⟩ := conn x y
    induction p with
    | nil => exact Reachable.rfl
    | cons edge _ ih =>
      let e := X.dart edge
      let B := X.block e
      have first : X.edgeBlockGraph.Adj (.inl e.fst) (.inr B) := ⟨e, rfl, rfl⟩
      have second : X.edgeBlockGraph.Adj (.inr B) (.inl e.snd) := ⟨e.symm, X.block_symm e, rfl⟩
      exact first.reachable.trans (second.reachable.trans ih)
  have reaches (v : V ⊕ X.EdgeBlock) : ∃ x : V, X.edgeBlockGraph.Reachable v (.inl x) := by
    cases v with
    | inl x => exact ⟨x, Reachable.rfl⟩
    | inr B =>
      induction B using Quotient.inductionOn with
      | _ e =>
        have edge : X.edgeBlockGraph.Adj (.inr (X.block e)) (.inl e.fst) := ⟨e, rfl, rfl⟩
        exact ⟨e.fst, edge.reachable⟩
  intro u v
  obtain ⟨x, start⟩ := reaches u
  obtain ⟨y, stop⟩ := reaches v
  exact start.trans ((join x y).trans stop.symm)

private noncomputable def blockPullback (w : Cochain (V ⊕ X.EdgeBlock)) : Cochain V := by
  classical
  let value (x y : V) := if h : X.graph.Adj x y then
    w.value (.inl x) (.inr (X.block (X.dart h))) + w.value (.inr (X.block (X.dart h))) (.inl y)
    else 0
  refine ⟨value, ?_, ?_⟩
  · intro x y
    by_cases h : X.graph.Adj x y
    · have step := X.block_symm (X.dart h)
      change X.block (X.dart h.symm) = X.block (X.dart h) at step
      simp [value, h, h.symm, step, w.symm (.inr _) (.inl _), add_comm]
    · simp [value, h, show ¬ X.graph.Adj y x from fun hy => h hy.symm]
  · intro x
    simp [value]

private theorem blockPullback_closed (w : Cochain (V ⊕ X.EdgeBlock)) :
    X.Closed (X.blockPullback w) := by
  intro x y z tri
  let e := X.side tri
  let d := X.side (X.rotate tri)
  let c := (X.side (X.rotate (X.rotate tri))).symm
  let b := X.block (X.dart e)
  have yz : X.block (X.dart d) = b := (X.block_face tri).symm
  have xz : X.block (X.dart c) = b := (X.block_face_across tri).symm
  simp only [blockPullback, dite_eq_left e, dite_eq_left d, dite_eq_left c, yz, xz]
  change (w.value (.inl x) (.inr b) + w.value (.inr b) (.inl y)) +
    (w.value (.inl y) (.inr b) + w.value (.inr b) (.inl z)) = _
  rw [w.symm (.inl y), ← add_assoc _ (w.value (.inr b) (.inl y)),
    add_assoc (w.value (.inl x) (.inr b)), add_self_modTwo, add_zero]

private theorem exists_block_potential (exactness : X.Exact) (w : Cochain (V ⊕ X.EdgeBlock)) :
    ∃ F : V ⊕ X.EdgeBlock → ZMod 2, ∀ ⦃u v⦄, X.edgeBlockGraph.Adj u v → F u + F v = w.value u v := by
  classical
  obtain ⟨f, potential⟩ := exactness (X.blockPullback w) (X.blockPullback_closed w)
  let read (e : X.graph.Dart) : ZMod 2 := f e.fst + w.value (.inl e.fst) (.inr (X.block e))
  have mate (e : X.graph.Dart) : read e = f e.snd + w.value (.inl e.snd) (.inr (X.block e)) := by
    have vals := potential e.adj
    simp only [blockPullback, dite_eq_left e.adj] at vals
    have eq : f e.fst = f e.snd +
        (w.value (.inl e.fst) (.inr (X.block e)) + w.value (.inl e.snd) (.inr (X.block e))) := by
      apply add_eq_iff_eq_add.mp
      exact vals.trans (congrArg _ (w.symm _ _))
    change f e.fst + _ = _
    rw [eq, add_assoc, add_comm (w.value (.inl e.fst) (.inr (X.block e))),
      add_assoc, add_self_modTwo, add_zero]
  have sameEdge (e d : X.graph.Dart) (same : e.edge = d.edge) : read e = read d := by
    rcases (dart_edge_eq_iff e d).mp same with rfl | rfl
    · rfl
    · rw [mate d]
      change _ + w.value _ (.inr (X.block d.symm)) = _
      rw [X.block_symm]
      rfl
  have sameTriangle {x y z : V} (tri : X.face x y z) (e : X.graph.Dart)
      (side : X.IsSide e x y z) : read e = read (X.dart (X.side tri)) := by
    let a := X.dart (X.side tri)
    let b := X.dart (X.side (X.rotate tri))
    let c := X.dart (X.side (X.rotate (X.rotate tri)))
    have ab : X.block a = X.block b := X.block_face tri
    have bc : X.block b = X.block c := X.block_face (X.rotate tri)
    have reads_ab : read a = read b := by
      rw [mate a]
      change f y + w.value (.inl y) (.inr (X.block a)) = f y + w.value (.inl y) (.inr (X.block b))
      rw [ab]
    have reads_bc : read b = read c := by
      rw [mate b]
      change f z + w.value (.inl z) (.inr (X.block b)) = f z + w.value (.inl z) (.inr (X.block c))
      rw [bc]
    rcases side with first | second | third
    · exact sameEdge e a first
    · exact (sameEdge e b second).trans reads_ab.symm
    · exact (sameEdge e c third).trans (reads_ab.trans reads_bc).symm
  have respects (e d : X.graph.Dart) (h : Relation.EqvGen X.EdgeStep e d) : read e = read d := by
    induction h with
    | rel e d step =>
      rcases step with same | ⟨x, y, z, face, first, second⟩
      · exact sameEdge e d same
      · exact (sameTriangle face e first).trans (sameTriangle face d second).symm
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ first second => exact first.trans second
  let atBlock : X.EdgeBlock → ZMod 2 := Quotient.lift read respects
  let F := Sum.elim f atBlock
  have incidence (x : V) (B : X.EdgeBlock) (h : X.Incident B x) :
      F (.inl x) + F (.inr B) = w.value (.inl x) (.inr B) := by
    obtain ⟨e, rfl, rfl⟩ := h
    change f e.fst + (f e.fst + _) = _
    rw [← add_assoc, add_self_modTwo, zero_add]
  refine ⟨F, ?_⟩
  rintro (x|b) (y|d) h
  · exact False.elim h
  · exact incidence x d h
  · rw [add_comm, w.symm]
    exact incidence y b h
  · exact False.elim h

theorem edgeBlockGraph_tree (conn : X.graph.Connected) (exactness : X.Exact) :
    X.edgeBlockGraph.IsTree := by
  let _ := conn.nonempty
  refine ⟨⟨X.edgeBlockGraph_preconnected conn.preconnected⟩, ?_⟩
  apply (flag X.edgeBlockGraph).acyclic_of_exact_of_no_faces
  · exact fun w _ => X.exists_block_potential exactness w
  rintro (a|A) (b|B) (c|C) ⟨ab, bc, ca⟩ <;> contradiction

end WellNestedWordProblem.FiniteCyclicHierarchy.Complex

#print axioms WellNestedWordProblem.FiniteCyclicHierarchy.Complex.edgeBlockGraph_tree

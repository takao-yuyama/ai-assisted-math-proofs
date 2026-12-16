import WellNestedWordProblem.FiniteCyclicHierarchy.ResolutionLocal
import WellNestedWordProblem.FiniteCyclicHierarchy.EdgeBlocks

/-! Assemble the local components over the target tree. Each track gives
one edge of the assembled graph. The corridor of every source edge maps
into the assembled graph. -/

namespace WellNestedWordProblem.FiniteCyclicHierarchy.Placement

open SimpleGraph
open WellNestedWordProblem.FiniteCyclicHierarchy.Complex.LocalResolution (port port_of_none port_of_some portCrossing tag)
variable {G : Type} [Group G] {P : ActionComplex G} {S : ResolutionTree G}
variable (L : Placement P S)

abbrev Node := (m : S.V) × (L.localComplex m).graph.ConnectedComponent

noncomputable def nodeAt (m : S.V) (v : L.LocalVertex m) : L.Node := ⟨m, (L.localComplex m).graph.connectedComponentMk v⟩

noncomputable def sourceNode (e : S.graph.Dart) (q : L.Track e) : L.Node := L.nodeAt e.fst (L.sourcePort e q)
noncomputable def targetNode (e : S.graph.Dart) (q : L.Track e) : L.Node := L.nodeAt e.snd (L.targetPort e q)

noncomputable def resolvedGraph : SimpleGraph L.Node where
  Adj u v := ∃ (e : S.graph.Dart) (q : L.Track e),
    (L.sourceNode e q = u ∧ L.targetNode e q = v) ∨
    (L.sourceNode e q = v ∧ L.targetNode e q = u)
  symm := ⟨fun {_ _} ⟨e, q, h⟩ => ⟨e, q, h.symm⟩⟩
  loopless := ⟨by
    rintro u ⟨e, q, ⟨first, second⟩ | ⟨first, second⟩⟩ <;>
      exact e.adj.ne (congrArg Sigma.fst (first.trans second.symm))⟩

theorem resolved_adj_projects {u v : L.Node} (adj : L.resolvedGraph.Adj u v) :
    S.graph.Adj u.fst v.fst := by
  obtain ⟨e, q, edge | edge⟩ := adj
  · obtain ⟨rfl, rfl⟩ := edge
    exact e.adj
  · obtain ⟨rfl, rfl⟩ := edge
    exact e.adj.symm

/-- The local component through which a source edge passes at a
vertex between its two placed ends. -/
noncomputable def alongNode (e : P.complex.graph.Dart) {m : S.V}
    (here : (L.route e.fst).Between (L.route e.snd) m) : L.Node :=
  L.nodeAt m (port P.complex (L.branch m) e.adj
    (L.distinct_tags_of_between e.adj.ne here))

theorem alongNode_symm (e : P.complex.graph.Dart) {m : S.V}
    (here : (L.route e.fst).Between (L.route e.snd) m) :
    L.alongNode e.symm ((TreeOrientation.between_comm _ _).mp here) = L.alongNode e here := by
  apply congrArg (Sigma.mk m)
  apply ConnectedComponent.sound
  have different := L.distinct_tags_of_between e.adj.ne here
  have edge : (L.localComplex m).graph.Adj
      (port P.complex (L.branch m) e.adj.symm (Ne.symm different))
      (port P.complex (L.branch m) e.adj different) := ⟨e.snd, e.fst, e.adj.symm, Ne.symm different, rfl, rfl⟩
  exact edge.reachable

/-- When the source route points along a target edge, the source-edge
corridor passes across exactly its corresponding track. -/
private theorem alongNode_across (e : P.complex.graph.Dart) {m n : S.V}
    (here : (L.route e.fst).Between (L.route e.snd) m)
    (next : (L.route e.fst).forward m n) :
    L.resolvedGraph.Adj (L.alongNode e here)
      (L.alongNode e ((L.route e.fst).between_next (L.route e.snd) here next)) := by
  let d : S.graph.Dart := ⟨(m, n), (L.route e.fst).adjacent next⟩
  have forward : L.edgeColor d e.fst = true := (L.edgeColor_def d e.fst).mpr next
  have backward : L.edgeColor d e.snd = false :=
    Bool.eq_false_of_ne_true (fun eq => here n next ((L.edgeColor_def d e.snd).mp eq))
  let cross : P.complex.Crossing (L.edgeColor d) := ⟨e.snd, e.fst, e.adj.symm, backward, forward⟩
  let q := P.complex.track _ cross
  refine ⟨d, q, Or.inl ⟨?_, ?_⟩⟩
  · have go : L.branch m e.fst = some (⟨n, d.adj⟩ : L.Direction m) := L.branch_eq_some.mpr next
    have eq := port_of_some P.complex (L.branch m) e.adj (L.distinct_tags_of_between e.adj.ne here) go
    exact congrArg (L.nodeAt m) eq.symm
  · let atN := (L.route e.fst).between_next (L.route e.snd) here next
    have back : (L.route e.snd).forward n m := ((L.route e.snd).opposite d.adj.symm).mpr (here n next)
    have go : L.branch n e.snd = some (⟨m, d.adj.symm⟩ : L.Direction n) := L.branch_eq_some.mpr back
    have eq := port_of_some P.complex (L.branch n) e.adj.symm
      (Ne.symm (L.distinct_tags_of_between e.adj.ne atN)) go
    exact (congrArg (L.nodeAt n) eq.symm).trans (L.alongNode_symm e atN)

theorem alongNode_connected (e : P.complex.graph.Dart) {m n : S.V}
    (atM : (L.route e.fst).Between (L.route e.snd) m) (atN : (L.route e.fst).Between (L.route e.snd) n) :
    L.resolvedGraph.Reachable (L.alongNode e atM) (L.alongNode e atN) := by
  let A := L.route e.fst
  let B := L.route e.snd
  let f : A.corridor B →g L.resolvedGraph :=
    { toFun := fun v => L.alongNode e v.property
      map_rel' := by
        intro u v edge
        rcases edge with go | go
        · exact L.alongNode_across e u.property go
        · rw [← L.alongNode_symm e u.property, ← L.alongNode_symm e v.property]
          exact L.alongNode_across e.symm ((TreeOrientation.between_comm A B).mp u.property) go }
  exact (A.corridor_preconnected B S.isTree ⟨m, atM⟩ ⟨n, atN⟩).map f

private theorem sameNode_of_triangle {x y z : P.V} (face : P.complex.face x y z)
    (m : S.V) (median : (L.route x).Median (L.route y) (L.route z) m) :
    let oriented := (L.route x).median_between (L.route y) (L.route z) median
    L.alongNode (P.complex.dart (P.complex.side face)) oriented.1 =
      L.alongNode (P.complex.dart (P.complex.side (P.complex.rotate face))) oriented.2.1 := by
  intro oriented
  apply congrArg (Sigma.mk m)
  apply ConnectedComponent.sound
  have xy := L.distinct_tags_of_between (P.complex.side face).ne oriented.1
  have yz := L.distinct_tags_of_between (P.complex.side (P.complex.rotate face)).ne oriented.2.1
  have zx := L.distinct_tags_of_between (P.complex.side (P.complex.rotate (P.complex.rotate face))).ne oriented.2.2
  exact ((L.localComplex m).side ⟨x, y, z, face, xy, yz, zx, rfl, rfl, rfl⟩).reachable

private theorem edgeNodes_around_triangle {x y z : P.V} (face : P.complex.face x y z) (m : S.V)
    (median : (L.route x).Median (L.route y) (L.route z) m) :
    let e₁ := P.complex.dart (P.complex.side face)
    let e₂ := P.complex.dart (P.complex.side (P.complex.rotate face))
    let e₃ := P.complex.dart (P.complex.side (P.complex.rotate (P.complex.rotate face)))
    let oriented := (L.route x).median_between (L.route y) (L.route z) median
    L.alongNode e₁ oriented.1 = L.alongNode e₂ oriented.2.1 ∧
    L.alongNode e₂ oriented.2.1 = L.alongNode e₃ oriented.2.2 := by
  have permutation : (L.route y).Median (L.route z) (L.route x) m := by
    intro w
    rintro (h|h|h)
    · exact median w (Or.inr (Or.inl h))
    · exact median w (Or.inr (Or.inr h))
    · exact median w (Or.inl h)
  exact ⟨L.sameNode_of_triangle face m median,
    L.sameNode_of_triangle (P.complex.rotate face) m permutation⟩

/-- Each local vertex is represented by a port of a source edge. -/
theorem localVertex_has_port
    (incident : ∀ x : P.V, ∃ y, P.complex.graph.Adj x y) (m : S.V) (site : L.LocalVertex m) :
    ∃ (e : P.complex.graph.Dart) (mid : (L.route e.fst).Between (L.route e.snd) m),
      port P.complex (L.branch m) e.adj (L.distinct_tags_of_between e.adj.ne mid) = site := by
  cases site with
  | inl u =>
    obtain ⟨y, edge⟩ := incident u.val
    have anchor : (L.route u.val).Sink m := L.branch_eq_none.mp u.property
    let e := P.complex.dart edge
    let mid : (L.route e.fst).Between (L.route e.snd) m := fun z hz => (anchor z hz).elim
    exact ⟨e, mid, port_of_none _ _ _ _ u.property⟩
  | inr attached =>
    obtain ⟨d, q⟩ := attached
    induction q using Quotient.inductionOn with
    | _ crossing =>
      let e := P.complex.dart crossing.edge.symm
      let tr : S.graph.Dart := ⟨(m, d.val), d.property⟩
      have left : (L.route crossing.target).forward m d.val :=
        (L.edgeColor_def tr crossing.target).mp crossing.to_true
      have right : ¬ (L.route crossing.source).forward m d.val := by
        intro h
        exact Bool.false_ne_true (crossing.from_false.symm.trans
          ((L.edgeColor_def tr crossing.source).mpr h))
      let mid : (L.route e.fst).Between (L.route e.snd) m :=
        (L.route crossing.target).between_of_separating (L.route crossing.source) left right
      refine ⟨e, mid, ?_⟩
      have eq := port_of_some P.complex (L.branch m) e.adj (L.distinct_tags_of_between e.adj.ne mid)
        (L.branch_eq_some.mpr left)
      rw [eq]
      apply congrArg (fun q => (Sum.inr ⟨d, q⟩ : L.LocalVertex m))
      exact congrArg (P.complex.track _) (Complex.Crossing.ext rfl rfl)

theorem node_has_edge
    (incident : ∀ x : P.V, ∃ y, P.complex.graph.Adj x y) (p : L.Node) :
    ∃ (e : P.complex.graph.Dart) (mid : (L.route e.fst).Between (L.route e.snd) p.fst),
    L.alongNode e mid = p := by
  obtain ⟨m, c⟩ := p
  induction c using ConnectedComponent.ind with
  | _ site =>
    obtain ⟨e, mid, value⟩ := L.localVertex_has_port incident m site
    exact ⟨e, mid, congrArg (L.nodeAt m) value⟩

theorem source_incident (face : Nonempty P.Face) (x : P.V) : ∃ y, P.complex.graph.Adj x y := by
  let e := P.complex.dart (P.complex.side face.some.property)
  by_cases atX : x = e.fst
  · exact ⟨e.snd, atX.symm ▸ e.adj⟩
  · obtain ⟨p⟩ := P.connected x e.fst
    cases p with
    | nil => exact (atX rfl).elim
    | cons adj _ => exact ⟨_, adj⟩

theorem edge_corridor_nonempty (e : P.complex.graph.Dart) :
    ∃ m, (L.route e.fst).Between (L.route e.snd) m :=
  (L.route e.fst).exists_between (L.route e.snd) (L.separated_ends e.fst e.snd e.adj)

private theorem alongNode_same_edge (e d : P.complex.graph.Dart) (same : e.edge = d.edge)
    {m n : S.V} (atM : (L.route e.fst).Between (L.route e.snd) m)
    (atN : (L.route d.fst).Between (L.route d.snd) n) :
    L.resolvedGraph.Reachable (L.alongNode e atM) (L.alongNode d atN) := by
  rcases (dart_edge_eq_iff e d).mp same with rfl | rfl
  · exact L.alongNode_connected e atM atN
  · have atM' := (TreeOrientation.between_comm _ _).mpr atM
    rw [L.alongNode_symm d atM']
    exact L.alongNode_connected d atM' atN

private theorem alongNode_same_face {x y z : P.V} (face : P.complex.face x y z)
    (e d : P.complex.graph.Dart) (he : P.complex.IsSide e x y z) (hd : P.complex.IsSide d x y z)
    {m n : S.V} (atM : (L.route e.fst).Between (L.route e.snd) m)
    (atN : (L.route d.fst).Between (L.route d.snd) n) :
    L.resolvedGraph.Reachable (L.alongNode e atM) (L.alongNode d atN) := by
  obtain ⟨v, median, _⟩ := L.exists_median face
  obtain ⟨first, second⟩ := L.edgeNodes_around_triangle face v median
  let through := (L.route x).median_between (L.route y) (L.route z) median
  let a := P.complex.dart (P.complex.side face)
  let b := P.complex.dart (P.complex.side (P.complex.rotate face))
  let c := P.complex.dart (P.complex.side (P.complex.rotate (P.complex.rotate face)))
  have runs (f : P.complex.graph.Dart) (hf : P.complex.IsSide f x y z)
      (w : S.V) (atW : (L.route f.fst).Between (L.route f.snd) w) :
      L.resolvedGraph.Reachable (L.alongNode f atW) (L.alongNode a through.1) := by
    rcases hf with hit | hit | hit
    · exact L.alongNode_same_edge f a hit atW through.1
    · exact first.symm ▸ L.alongNode_same_edge f b hit atW through.2.1
    · exact (first.trans second).symm ▸ L.alongNode_same_edge f c hit atW through.2.2
  exact (runs e he m atM).trans (runs d hd n atN).symm

private theorem alongNode_same_edge_block (e d : P.complex.graph.Dart)
    (same : P.complex.block e = P.complex.block d) {m n : S.V}
    (atM : (L.route e.fst).Between (L.route e.snd) m) (atN : (L.route d.fst).Between (L.route d.snd) n) :
    L.resolvedGraph.Reachable (L.alongNode e atM) (L.alongNode d atN) := by
  have step := Quotient.exact (s := P.complex.edgeBlockSetoid) same
  change Relation.EqvGen P.complex.EdgeStep e d at step
  clear same
  induction step generalizing m n with
  | rel e d h =>
    rcases h with same | ⟨x, y, z, face, he, hd⟩
    · exact L.alongNode_same_edge e d same atM atN
    · exact L.alongNode_same_face face e d he hd atM atN
  | refl => exact L.alongNode_connected _ atM atN
  | symm _ _ _ ih => exact (ih atN atM).symm
  | trans e f d _ _ first second =>
    obtain ⟨v, between⟩ := L.edge_corridor_nonempty f
    exact (first atM between).trans (second between atN)

theorem resolvedGraph_connected (face : Nonempty P.Face)
    (single : ∀ e d : P.complex.graph.Dart, P.complex.block e = P.complex.block d) :
    L.resolvedGraph.Connected := by
  let t := face.some
  let e := P.complex.dart (P.complex.side t.property)
  obtain ⟨m, between⟩ := L.edge_corridor_nonempty e
  let _ : Nonempty L.Node := ⟨L.alongNode e between⟩
  refine ⟨fun u v => ?_⟩
  obtain ⟨a, atU, uEq⟩ := L.node_has_edge (fun x => source_incident (P := P) face x) u
  obtain ⟨b, atV, vEq⟩ := L.node_has_edge (fun x => source_incident (P := P) face x) v
  rw [← uEq, ← vEq]
  exact L.alongNode_same_edge_block a b (single a b) atU atV

end Placement
end WellNestedWordProblem.FiniteCyclicHierarchy

#print axioms WellNestedWordProblem.FiniteCyclicHierarchy.Placement.resolvedGraph_connected

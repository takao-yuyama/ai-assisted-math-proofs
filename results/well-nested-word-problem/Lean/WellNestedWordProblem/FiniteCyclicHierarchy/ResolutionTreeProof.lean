import WellNestedWordProblem.FiniteCyclicHierarchy.ResolutionCutLocal

/-! Each track cuts precisely its single edge in the resolved graph.
Together with connectivity this proves that the resolved graph is a tree. -/

namespace WellNestedWordProblem.FiniteCyclicHierarchy.Placement

open SimpleGraph
open WellNestedWordProblem.FiniteCyclicHierarchy.Complex.LocalResolution (port port_of_some tag)
variable {G : Type} [Group G] {P : ActionComplex G} {S : ResolutionTree G}
variable (L : Placement P S)

variable {e : S.graph.Dart} {q : L.Track e} {f : P.V → ZMod 2}
variable (p : L.LocalTrackPotential (q := q) f)

private theorem const_on_local_adj {m : S.V} {u v : L.LocalVertex m}
    (adj : (L.localComplex m).graph.Adj u v) : p.value m u = p.value m v := by
  obtain ⟨x, y, edge, diff, rfl, rfl⟩ := adj
  obtain same | same := L.some_endpoint_sameShore e diff
  · exact (p.read edge diff x (Or.inl rfl) same).trans
      (p.read edge.symm (Ne.symm diff) x (Or.inr rfl) same).symm
  · exact (p.read edge diff y (Or.inr rfl) same).trans
      (p.read edge.symm (Ne.symm diff) y (Or.inl rfl) same).symm

noncomputable def nodeValue (u : L.Node) : ZMod 2 :=
  u.snd.lift (p.value u.fst) (fun _ _ path simple => by
    clear simple
    induction path with
    | nil => rfl
    | cons edge _ rest => exact (L.const_on_local_adj p edge).trans rest)

private theorem read_source (d : S.graph.Dart) (r : P.complex.Crossing (L.edgeColor d)) {x : P.V}
    (onEdge : x = r.source ∨ x = r.target) (same : L.SameShore e d.fst x) :
    L.nodeValue p (L.sourceNode d (P.complex.track _ r)) = f x := by
  have choice : L.branch d.fst r.target = some (⟨d.snd, d.adj⟩ : L.Direction d.fst) :=
    L.branch_eq_some.mpr ((L.edgeColor_def d r.target).mp r.to_true)
  have diff : tag (L.branch d.fst) r.target ≠ tag (L.branch d.fst) r.source :=
    Ne.symm (L.crossing_tags r)
  have eq := port_of_some P.complex (L.branch d.fst) r.edge.symm diff choice
  have read := p.read r.edge.symm diff x onEdge.symm same
  change p.value d.fst (L.sourcePort d (P.complex.track _ r)) = _
  rw [eq] at read
  exact read

private theorem read_target (d : S.graph.Dart) (r : P.complex.Crossing (L.edgeColor d)) {x : P.V}
    (onEdge : x = r.source ∨ x = r.target) (same : L.SameShore e d.snd x) :
    L.nodeValue p (L.targetNode d (P.complex.track _ r)) = f x :=
  L.read_source p d.symm (r.flip (L.opposite_color d)) onEdge.symm same

open Classical in
private theorem values_across (h : L.IsTrackPotential q f) (d : L.Track e) :
    L.nodeValue p (L.sourceNode e d) + L.nodeValue p (L.targetNode e d) =
      if d = q then 1 else 0 := by
  classical
  induction d using Quotient.inductionOn with
  | _ r =>
    have first : L.SameShore e e.fst r.source := r.from_false.trans (source_shoreColor e).symm
    have second : L.SameShore e e.snd r.target := r.to_true.trans (target_shoreColor e).symm
    change L.nodeValue p (L.sourceNode e (P.complex.track _ r)) +
      L.nodeValue p (L.targetNode e (P.complex.track _ r)) = _
    rw [L.read_source p e r (Or.inl rfl) first, L.read_target p e r (Or.inr rfl) second, h r.edge]
    exact P.complex.trackCochain_on_crossing (L.edgeColor e) q r

private theorem values_off (d : S.graph.Dart) (ne : d.edge ≠ e.edge) (s : L.Track d) :
    L.nodeValue p (L.sourceNode d s) = L.nodeValue p (L.targetNode d s) := by
  induction s using Quotient.inductionOn with
  | _ r =>
    have tagNe : tag (L.branch d.fst) r.source ≠ tag (L.branch d.fst) r.target := L.crossing_tags r
    have eq := shoreColor_agrees_except d.adj ne
    rcases L.some_endpoint_sameShore e tagNe with left | right
    · have reaches : L.SameShore e d.snd r.source := left.trans eq
      exact (L.read_source p d r (Or.inl rfl) left).trans (L.read_target p d r (Or.inl rfl) reaches).symm
    · have reaches : L.SameShore e d.snd r.target := right.trans eq
      exact (L.read_source p d r (Or.inr rfl) right).trans (L.read_target p d r (Or.inr rfl) reaches).symm

theorem sourceNode_flip (d : S.graph.Dart) (s : L.Track d) :
    L.sourceNode d.symm (Complex.flipTrack (L.opposite_color d) s) = L.targetNode d s := rfl

theorem targetNode_flip (d : S.graph.Dart) (s : L.Track d) :
    L.targetNode d.symm (Complex.flipTrack (L.opposite_color d) s) = L.sourceNode d s := by
  exact congrArg (L.sourceNode d)
    (Complex.flipTrack_flipTrack (L.opposite_color d) (L.opposite_color d.symm) s)

private theorem same_values_when_other (h : L.IsTrackPotential q f) (d : S.graph.Dart) (s : L.Track d)
    (other : s(L.sourceNode d s, L.targetNode d s) ≠ s(L.sourceNode e q, L.targetNode e q)) :
    L.nodeValue p (L.sourceNode d s) = L.nodeValue p (L.targetNode d s) := by
  classical
  by_cases same : d.edge = e.edge
  · rcases (dart_edge_eq_iff d e).mp same with rfl | rfl
    · have diff : s ≠ q := fun eq => other (eq ▸ rfl)
      have zero := L.values_across p h s
      rw [ite_eq_right diff] at zero
      simpa only [add_zero] using Complex.add_eq_iff_eq_add.mp zero
    · let r := Complex.flipTrack (L.opposite_color e.symm) s
      have source : L.sourceNode e r = L.targetNode e.symm s := L.sourceNode_flip e.symm s
      have target : L.targetNode e r = L.sourceNode e.symm s := L.targetNode_flip e.symm s
      have diff : r ≠ q := by
        intro eq
        apply other
        rw [← target, ← source, eq, Sym2.eq_swap]
      have zero := L.values_across p h r
      have zValue : L.nodeValue p (L.sourceNode e r) + L.nodeValue p (L.targetNode e r) = 0 :=
        zero.trans (if_neg diff)
      rw [source, target, add_comm] at zValue
      simpa only [add_zero] using Complex.add_eq_iff_eq_add.mp zValue
  · exact L.values_off p d same s

theorem resolvedGraph_acyclic : L.resolvedGraph.IsAcyclic := by
  classical
  apply Complex.acyclic_of_cuts
  intro u v adjacent
  obtain ⟨e, q, orientation⟩ := adjacent
  obtain ⟨f, h⟩ := P.complex.exists_track_potential (L.edgeColor e) P.exactness q
  obtain ⟨p⟩ := L.exists_local_track_potential (show L.IsTrackPotential q f from h)
  have sum : L.nodeValue p (L.sourceNode e q) + L.nodeValue p (L.targetNode e q) = 1 := by
    exact (L.values_across p h q).trans (if_pos rfl)
  have different : L.nodeValue p (L.sourceNode e q) ≠ L.nodeValue p (L.targetNode e q) := by
    intro same
    rw [same, Complex.add_self_modTwo] at sum
    exact zero_ne_one sum
  have along (a b : L.Node) (adj : L.resolvedGraph.Adj a b)
      (ne : s(a, b) ≠ s(L.sourceNode e q, L.targetNode e q)) :
      L.nodeValue p a = L.nodeValue p b := by
    obtain ⟨d, r, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := adj
    · exact L.same_values_when_other p h d r ne
    · exact (L.same_values_when_other p h d r (fun eq => ne (Sym2.eq_swap.trans eq))).symm
  rcases orientation with edge | edge
  · obtain ⟨rfl, rfl⟩ := edge
    exact ⟨L.nodeValue p, different, fun {_ _} adj ne => along _ _ adj ne⟩
  · obtain ⟨rfl, rfl⟩ := edge
    exact ⟨L.nodeValue p, Ne.symm different, fun {_ _} adj ne =>
      along _ _ adj (fun same => ne (same.trans Sym2.eq_swap))⟩

theorem resolvedGraph_isTree (face : Nonempty P.Face)
    (single : ∀ e d : P.complex.graph.Dart, P.complex.block e = P.complex.block d) :
    L.resolvedGraph.IsTree :=
  ⟨L.resolvedGraph_connected face single, L.resolvedGraph_acyclic⟩

end WellNestedWordProblem.FiniteCyclicHierarchy.Placement

#print axioms WellNestedWordProblem.FiniteCyclicHierarchy.Placement.resolvedGraph_isTree

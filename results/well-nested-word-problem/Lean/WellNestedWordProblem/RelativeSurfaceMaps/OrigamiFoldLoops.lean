import WellNestedWordProblem.RelativeSurfaceMaps.OrigamiFoldGraph
import WellNestedWordProblem.RelativeSurfaceMaps.UnfoldedLoopGroups

/-! A single origami fold induces an injection on based loop groups. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami.FoldStep

open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E : Type} {w : Multiword I E} {H : PeripheralGraph w} {A : Origami H}
variable (F : A.FoldStep) (essential : A.Essential) (separated : A.SeparatesVisits)

private noncomputable def foldGauge {K : Type} [Group K] (label : H.E' → K) (v : H.V) : K :=
  open Classical in
  if v = F.firstTerminal then (lit label F.second)⁻¹ * lit label F.first else 1

include essential in
private theorem gauged_pair {K : Type} [Group K] (label : H.E' → K) :
    gauged H.src H.dst (F.foldGauge label) label F.first.1 =
      gauged H.src H.dst (F.foldGauge label) label F.second.1 := by
  classical
  let adjusted := gauged H.src H.dst (F.foldGauge label) label
  have directed : lit adjusted F.first = lit adjusted F.second := by
    change lit (gauged H.src H.dst (F.foldGauge label) label) F.first =
      lit (gauged H.src H.dst (F.foldGauge label) label) F.second
    rw [gauged_lit, gauged_lit, F.sameOrigin]
    change F.foldGauge label (initialEnd H.src H.dst F.second) * lit label F.first *
        (F.foldGauge label F.firstTerminal)⁻¹ =
      F.foldGauge label (initialEnd H.src H.dst F.second) * lit label F.second *
        (F.foldGauge label F.secondTerminal)⁻¹
    rw [show F.foldGauge label F.firstTerminal = (lit label F.second)⁻¹ * lit label F.first
      from by simp [foldGauge],
      show F.foldGauge label F.secondTerminal = 1
      from by simp [foldGauge, (F.terminal_ne essential).symm]]
    group
  change signed F.first.2 (adjusted F.first.1) = signed F.second.2 (adjusted F.second.1) at directed
  rw [← F.signs] at directed
  exact (signed_twice F.first.2 _).symm.trans
    ((congrArg (signed F.first.2) directed).trans (signed_twice F.first.2 _))

/-- Reading the folded word with adjusted labels recovers the old
loop up to the conjugation at its basepoint. -/
theorem fold_loopMap_injective (u : H.V) :
    Function.Injective ((F.fold essential separated).projection.loopMap u) := by
  let P := (F.fold essential separated).projection
  let g := F.foldGauge (FreeGroup.of : H.E' → FreeGroup H.E')
  let labels := gauged H.src H.dst g FreeGroup.of
  let rewind : FreeGroup (F.folded essential separated).E' →* FreeGroup H.E' :=
    FreeGroup.lift (labels ∘ Subtype.val)
  have agreement : ∀ e, labels (F.edges.child e) = labels (F.edges.parent e) :=
    fun _ => F.gauged_pair essential FreeGroup.of
  have reads : (rewind : FreeGroup (F.folded essential separated).E' → FreeGroup H.E') ∘
      (FreeGroup.of ∘ P.edgeMap) = labels := by
    funext e
    change FreeGroup.lift (labels ∘ Subtype.val) (FreeGroup.of (F.edges.terminal e)) = labels e
    rw [FreeGroup.lift_apply_of]
    exact F.edges.map_terminal labels agreement e
  have recovered (y : H.loopGroup u) :
      rewind (P.edgeHom y.val) = g u * y.val * (g u)⁻¹ := by
    obtain ⟨p, path, read⟩ := y.property
    change value FreeGroup.of p = y.val at read
    rw [← read, P.edge_value, ← val_map, reads]
    exact gauged_value g FreeGroup.of path
  intro x y same
  have eq : rewind (P.edgeHom x.val) = rewind (P.edgeHom y.val) :=
    congrArg (fun z : (F.folded essential separated).loopGroup (P.vertexMap u) => rewind z.val) same
  rw [recovered x, recovered y] at eq
  exact Subtype.ext (mul_left_cancel (mul_right_cancel eq))

private theorem bridge_trace :
    ∃ p, Trace H.src H.dst F.firstTerminal p F.secondTerminal ∧
      value (FreeGroup.of ∘ (F.fold essential separated).projection.edgeMap) p = 1 := by
  let P := (F.fold essential separated).projection
  have one : Trace H.src H.dst F.firstTerminal [flip F.first]
      (initialEnd H.src H.dst F.second) := by
    simpa only [flip_twice, F.sameOrigin] using
      WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes.single_trace H.src H.dst (flip F.first)
  have two := WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes.single_trace H.src H.dst F.second
  have same : lit (FreeGroup.of ∘ P.edgeMap) F.first = lit (FreeGroup.of ∘ P.edgeMap) F.second :=
    congrArg (lit (FreeGroup.of : (F.folded essential separated).E' → _)) (F.dartMap_pair essential separated)
  refine ⟨[flip F.first] ++ [F.second], WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes.append_trace H.src H.dst one two, ?_⟩
  change value (FreeGroup.of ∘ P.edgeMap) ([flip F.first] ++ [F.second]) = 1
  simp only [val_append, val_cons, val_nil, mul_one, lit_flip, same, inv_mul_cancel]

private theorem trace_in_fibre (u v : H.V)
    (same : (F.fold essential separated).projection.vertexMap u =
      (F.fold essential separated).projection.vertexMap v) :
    ∃ p, Trace H.src H.dst u p v ∧
      value (FreeGroup.of ∘ (F.fold essential separated).projection.edgeMap) p = 1 := by
  rcases (F.vertices_eq_iff essential u v).mp same with eq | ⟨one,two⟩ | ⟨one,two⟩
  · subst v
    exact ⟨[], .nil _, rfl⟩
  · rw [one, two]
    exact F.bridge_trace essential separated
  · rw [one, two]
    obtain ⟨p, path, cancels⟩ := F.bridge_trace essential separated
    exact ⟨inverted p, WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes.reverse_trace H.src H.dst path, by
      rw [inverted_value, cancels, inv_one]⟩

/-- Lift a trace, joining unequal choices of vertices by paths with
trivial projected value. -/
private theorem lift_trace {x y : (F.folded essential separated).V}
    {p : Word (F.folded essential separated).E'}
    (path : Trace (F.folded essential separated).src (F.folded essential separated).dst x p y) :
    ∀ (u v : H.V), (F.fold essential separated).projection.vertexMap u = x →
      (F.fold essential separated).projection.vertexMap v = y →
      ∃ q, Trace H.src H.dst u q v ∧
        value (FreeGroup.of ∘ (F.fold essential separated).projection.edgeMap) q = value FreeGroup.of p := by
  let P := (F.fold essential separated).projection
  induction path with
  | nil vertex =>
    intro u v first last
    exact F.trace_in_fibre essential separated u v (first.trans last.symm)
  | cons d tail vertex traced ih =>
    intro u v first last
    obtain ⟨a, image⟩ := F.dart_surjective essential separated d
    have start : P.vertexMap (initialEnd H.src H.dst a) =
        initialEnd (F.folded essential separated).src (F.folded essential separated).dst d :=
      (P.origin a).trans
        (congrArg (initialEnd (F.folded essential separated).src (F.folded essential separated).dst) image)
    have stop : P.vertexMap (initialEnd H.src H.dst (flip a)) =
        initialEnd (F.folded essential separated).src (F.folded essential separated).dst (flip d) := by
      have reverse := P.origin (flip a)
      rw [P.dartMap_flip] at reverse
      exact reverse.trans (congrArg (initialEnd (F.folded essential separated).src (F.folded essential separated).dst ∘
        WellNestedWordProblem.SurfaceGraph.Polygon.flip) image)
    obtain ⟨before, leads, trivial⟩ := F.trace_in_fibre essential separated u
      (initialEnd H.src H.dst a) (first.trans start.symm)
    obtain ⟨after, continues, reads⟩ := ih (initialEnd H.src H.dst (flip a)) v stop last
    refine ⟨before ++ a :: after, WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes.append_trace H.src H.dst leads
      (.cons a after v continues), ?_⟩
    have letter : lit (FreeGroup.of ∘ P.edgeMap) a = lit FreeGroup.of d :=
      congrArg (lit (FreeGroup.of : (F.folded essential separated).E' → _)) image
    change value (FreeGroup.of ∘ P.edgeMap) (before ++ a :: after) = value FreeGroup.of (d :: tail)
    rw [val_append, trivial, one_mul, val_cons, letter, reads, val_cons]

/-- The one-fold projection is surjective on based loop groups. -/
theorem fold_loopMap_surjective (u : H.V) :
    Function.Surjective ((F.fold essential separated).projection.loopMap u) := by
  intro x
  obtain ⟨p, path, read⟩ := x.property
  obtain ⟨q, lift, agrees⟩ := F.lift_trace essential separated path u u rfl rfl
  refine ⟨⟨value FreeGroup.of q, ⟨q,lift,rfl⟩⟩, Subtype.ext ?_⟩
  change (F.fold essential separated).projection.edgeHom (value FreeGroup.of q) = x.val
  rw [Projection.edge_value]
  exact agrees.trans read

theorem fold_loopMap_bijective (u : H.V) :
    Function.Bijective ((F.fold essential separated).projection.loopMap u) :=
  ⟨F.fold_loopMap_injective essential separated u, F.fold_loopMap_surjective essential separated u⟩

end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami.FoldStep

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami.FoldStep.fold_loopMap_injective
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami.FoldStep.fold_loopMap_bijective

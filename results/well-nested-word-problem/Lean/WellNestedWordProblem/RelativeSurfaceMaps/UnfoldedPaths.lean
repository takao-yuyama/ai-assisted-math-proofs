import WellNestedWordProblem.RelativeSurfaceMaps.PeripheralUnfold
import WellNestedWordProblem.RelativeSurfaceMaps.LabeledLoops

/-! The two vertices identified by the fold are joined upstairs by a
two-edge path whose projected value cancels. This gives lifts of old
walks with the same value for every edge labelling. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

open WellNestedWordProblem.GraphPair WellNestedWordProblem.GraphPair.Whitehead
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes

variable {I E : Type} {w : Multiword I E} {G H : PeripheralGraph w}

/-- Every walk in the underlying simple graph is represented by
actual oriented edges, including when parallel edges are present. -/
theorem trace_of_reachable {V X : Type} (src dst : X → V) {u v : V}
    (reachable : (links src dst).Reachable u v) : ∃ p : Word X, Trace src dst u p v := by
  obtain ⟨path⟩ := reachable
  induction path with
  | nil => exact ⟨[],.nil _⟩
  | cons edge _ ih =>
    obtain ⟨p,tail⟩ := ih
    obtain ⟨e,forward | reverse⟩ := edge.2
    · refine ⟨(e,true)::p,(trace_cons ..).mpr ⟨forward.1.symm,?_⟩⟩
      change Trace src dst (dst e) p _
      rwa [forward.2]
    · refine ⟨(e,false)::p,(trace_cons ..).mpr ⟨reverse.2.symm,?_⟩⟩
      change Trace src dst (src e) p _
      rwa [reverse.1]

namespace Projection

variable (P : Projection H G)

theorem map_trace {u v : H.V} {p : Word H.E'} (walk : Trace H.src H.dst u p v) :
    Trace G.src G.dst (P.vertexMap u) (p.map P.dartMap) (P.vertexMap v) := by
  induction walk with
  | nil u => exact .nil _
  | cons d rest v walked ih =>
    rw [P.origin d]
    rw [P.origin (flip d), P.dartMap_flip] at ih
    exact .cons _ _ _ ih

theorem map_value {K : Type} [Group K] (label : G.E' → K) (p : Word H.E') :
    value label (p.map P.dartMap) = value (label ∘ P.edgeMap) p := by
  induction p with
  | nil => rfl
  | cons d p ih =>
    simp only [List.map_cons,val_cons,ih]
    rfl

end Projection

namespace TurnPartition

variable {a : Lit G.E'} (C : TurnPartition G a)

def bridge (a : Lit G.E') : Word (Option G.E') :=
  [(none,a.2),flip (some a.1,a.2)]

theorem bridge_trace :
    Trace C.source C.target none (bridge a) (some (G.splitSite a)) := by
  obtain ⟨outer,inner,common⟩ := C.fold_ends
  change initialEnd C.source C.target (none,a.2) = none at outer
  change initialEnd C.source C.target (some a.1,a.2) = some (G.splitSite a) at inner
  change initialEnd C.source C.target (flip (none,a.2)) =
    initialEnd C.source C.target (flip (some a.1,a.2)) at common
  have first := single_trace C.source C.target (none,a.2)
  have second := single_trace C.source C.target (flip (some a.1,a.2))
  rw [outer,common] at first
  rw [flip_twice,inner] at second
  exact append_trace C.source C.target first second

theorem bridge_value {K : Type} [Group K] (label : G.E' → K) :
    value (label ∘ forgetEdge a) (bridge a) = 1 := by
  simp only [bridge,val_cons,val_nil,mul_one,lit_flip]
  change lit (label ∘ forgetEdge a) (none,a.2) *
    (lit (label ∘ forgetEdge a) (none,a.2))⁻¹ = 1
  exact mul_inv_cancel _

/-- Any two vertices in a fold fibre are joined by a path which becomes
trivial after evaluating its projected edges. -/
theorem fiber_trace {K : Type} [Group K] (label : G.E' → K)
    (u v : Option G.V) (same : forgetVertex a u = forgetVertex a v) :
    ∃ p, Trace C.source C.target u p v ∧ value (label ∘ forgetEdge a) p = 1 := by
  rcases u with _ | u <;> rcases v with _ | v
  · exact ⟨[],.nil _,rfl⟩
  · change G.splitSite a = v at same
    subst v
    exact ⟨bridge a,C.bridge_trace,bridge_value label⟩
  · change u = G.splitSite a at same
    subst u
    refine ⟨inverted (bridge a),reverse_trace C.source C.target C.bridge_trace,?_⟩
    rw [inverted_value,bridge_value,inv_one]
  · change u = v at same
    subst v
    exact ⟨[],.nil _,rfl⟩

theorem forget_initialEnd (d : Lit (Option G.E')) :
    forgetVertex a (initialEnd C.source C.target d) =
      initialEnd G.src G.dst (forgetDart a d) := by
  rw [C.initialEnd_at,C.forget_vertexAt]

/-- Lift a walk between any chosen lifts of its endpoints. The
connecting paths at the split vertex do not affect its value. -/
theorem lift_trace {K : Type} [Group K] (label : G.E' → K)
    {x y : G.V} {p : Word G.E'} (walk : Trace G.src G.dst x p y)
    {u v : Option G.V} (first : forgetVertex a u = x) (last : forgetVertex a v = y) :
    ∃ q, Trace C.source C.target u q v ∧ value (label ∘ forgetEdge a) q = value label p := by
  induction walk generalizing u v with
  | nil x => exact C.fiber_trace label u v (first.trans last.symm)
  | cons d tail y follows ih =>
    let e : Lit (Option G.E') := (some d.1,d.2)
    have projection : forgetDart a e = d := Prod.eta _
    have start : forgetVertex a (initialEnd C.source C.target e) = initialEnd G.src G.dst d := by
      rw [C.forget_initialEnd,projection]
    have finish : forgetVertex a (initialEnd C.source C.target (flip e)) =
        initialEnd G.src G.dst (flip d) :=
      (C.forget_initialEnd _).trans (congrArg (initialEnd G.src G.dst)
        (congrArg WellNestedWordProblem.SurfaceGraph.Polygon.flip projection))
    obtain ⟨pre, approach, pre_value⟩ := C.fiber_trace label u _ (first.trans start.symm)
    obtain ⟨post, rest, post_value⟩ := ih finish last
    refine ⟨pre ++ e :: post, append_trace C.source C.target approach (.cons e post v rest), ?_⟩
    rw [val_append,val_cons,val_cons,pre_value,post_value,one_mul]
    rfl

/-- The split cannot separate vertices whose images are connected. -/
theorem lift_reachable (u v : C.graph.V)
    (reachable : (links G.src G.dst).Reachable (forgetVertex a u) (forgetVertex a v)) :
    (links C.graph.src C.graph.dst).Reachable u v := by
  obtain ⟨p,walk⟩ := trace_of_reachable G.src G.dst reachable
  obtain ⟨q,up,_⟩ := C.lift_trace FreeGroup.of walk (u := u) (v := v) rfl rfl
  exact WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes.connected C.source C.target id ⟨q,up,rfl⟩

theorem lift_preconnected (connected : (links G.src G.dst).Preconnected) :
    (links C.graph.src C.graph.dst).Preconnected :=
  fun u v => C.lift_reachable u v (connected _ _)

end TurnPartition
end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Projection.map_trace
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.TurnPartition.lift_trace

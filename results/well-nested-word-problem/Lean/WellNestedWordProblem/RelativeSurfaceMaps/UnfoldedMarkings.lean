import WellNestedWordProblem.RelativeSurfaceMaps.PeripheralUnfoldFinite
import WellNestedWordProblem.RelativeSurfaceMaps.UnfoldedLoopGroups
import WellNestedWordProblem.RelativeSurfaceMaps.CoreWhiteheadFamily

/-! The graph projections preserve the actual peripheral loop classes
after basing them by paths. These based loop maps compose through the
finite unfolding sequence. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

open Function WellNestedWordProblem.GraphPair WellNestedWordProblem.GraphPair.Whitehead
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes

variable {I E : Type} {w : Multiword I E}

def visitWord (G : PeripheralGraph w) (s : G.Visit) (n : ℕ) : Word G.E' :=
  List.ofFn (fun i : Fin n => G.dart (G.next^[i.val] s))

theorem visit_path (G : PeripheralGraph w) (s : G.Visit) (n : ℕ) :
    Trace G.src G.dst (G.vertex s) (G.visitWord s n) (G.vertex (G.next^[n] s)) :=
  read_path G.src G.dst G.next G.dart G.vertex (fun _ => rfl) G.step n s

/-- The peripheral circuit starting at a prescribed visit, transported
to a common basepoint along a given stem. -/
def basedCircuit (G : PeripheralGraph w) (u : G.V) (s : G.Visit) (n : ℕ)
    (closed : G.next^[n] s = s) {stem : Word G.E'}
    (path : Trace G.src G.dst u stem (G.vertex s)) : G.loopGroup u := by
  have unbased : Trace G.src G.dst (G.vertex s) (G.visitWord s n) (G.vertex s) := by
    simpa only [closed] using G.visit_path s n
  let signedValue := value (spelling (l := id)) stem
  have route : signedValue ∈ PathValues G.src G.dst id u (G.vertex s) := ⟨stem,path,rfl⟩
  have loop : value (spelling (l := id)) (G.visitWord s n) ∈ G.loopGroup (G.vertex s) :=
    ⟨_,unbased,rfl⟩
  exact ⟨signedValue * value FreeGroup.of (G.visitWord s n) * signedValue⁻¹,
    product_paths G.src G.dst id (product_paths G.src G.dst id route loop)
      (invert_path G.src G.dst id route)⟩

/-- Changing the stem to a peripheral circuit changes its based class
by a conjugation inside the based loop group. -/
theorem basedCircuit_conjugate (G : PeripheralGraph w) (u : G.V) (s : G.Visit) (n : ℕ)
    (closed : G.next^[n] s = s) {p q : Word G.E'}
    (first : Trace G.src G.dst u p (G.vertex s))
    (second : Trace G.src G.dst u q (G.vertex s)) :
    ∃ c : G.loopGroup u,
      G.basedCircuit u s n closed first = c * G.basedCircuit u s n closed second * c⁻¹ := by
  let x := value FreeGroup.of p
  let y := value FreeGroup.of q
  have enter : x ∈ PathValues G.src G.dst id u (G.vertex s) := ⟨p,first,rfl⟩
  have returnPath : y ∈ PathValues G.src G.dst id u (G.vertex s) := ⟨q,second,rfl⟩
  let c : G.loopGroup u :=
    ⟨x * y⁻¹,product_paths G.src G.dst id enter (invert_path G.src G.dst id returnPath)⟩
  refine ⟨c,Subtype.ext ?_⟩
  let circuit := value FreeGroup.of (G.visitWord s n)
  change x * circuit * x⁻¹ = (x * y⁻¹) * (y * circuit * y⁻¹) * (x * y⁻¹)⁻¹
  group

namespace Projection

variable {H G : PeripheralGraph w} (P : Projection H G)

theorem visit_iterate (s : H.Visit) (n : ℕ) :
    P.visitMap (H.next^[n] s) = G.next^[n] (P.visitMap s) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply',P.next,ih]

theorem map_visitWord (s : H.Visit) (n : ℕ) :
    (H.visitWord s n).map P.dartMap = G.visitWord (P.visitMap s) n := by
  simp only [visitWord,List.map_ofFn]
  congr 1
  funext i
  exact (P.dart _).trans (congrArg G.dart (P.visit_iterate s i.val))

theorem visit_closed (s : H.Visit) (n : ℕ) (closed : H.next^[n] s = s) :
    G.next^[n] (P.visitMap s) = P.visitMap s :=
  (P.visit_iterate s n).symm.trans (congrArg P.visitMap closed)

theorem map_stem {u : H.V} {s : H.Visit} {stem : Word H.E'}
    (path : Trace H.src H.dst u stem (H.vertex s)) :
    Trace G.src G.dst (P.vertexMap u) (stem.map P.dartMap) (G.vertex (P.visitMap s)) := by
  rw [← P.vertex]
  exact P.map_trace path

/-- A based peripheral circuit maps to the corresponding based
peripheral circuit, with projected stem and the same number of visits. -/
theorem basedCircuit_map (u : H.V) (s : H.Visit) (n : ℕ) (closed : H.next^[n] s = s)
    {stem : Word H.E'} (path : Trace H.src H.dst u stem (H.vertex s)) :
    P.loopMap u (H.basedCircuit u s n closed path) =
      G.basedCircuit (P.vertexMap u) (P.visitMap s) n (P.visit_closed s n closed) (P.map_stem path) := by
  have reads (q : Word H.E') :
      P.edgeHom (value FreeGroup.of q) = value FreeGroup.of (q.map P.dartMap) :=
    (P.edge_value q).trans (P.map_value FreeGroup.of q).symm
  apply Subtype.ext
  change P.edgeHom (value FreeGroup.of stem * value FreeGroup.of (H.visitWord s n) *
      (value FreeGroup.of stem)⁻¹) =
    value FreeGroup.of (stem.map P.dartMap) * value FreeGroup.of (G.visitWord (P.visitMap s) n) *
      (value FreeGroup.of (stem.map P.dartMap))⁻¹
  simp only [map_mul,map_inv,reads,P.map_visitWord]

end Projection

theorem Unfolding.preservesLoops {H G : PeripheralGraph w} {P : Projection H G}
    (chain : Unfolding P) : P.PreservesLoops := by
  induction chain with
  | refl => exact Projection.preserves_id _
  | step C _ ih => exact Projection.preserves_trans _ _ ih C.projection_preserves

theorem Unfolding.lift_reachable {H G : PeripheralGraph w} {P : Projection H G} (chain : Unfolding P) :
    ∀ u v : H.V, (links G.src G.dst).Reachable (P.vertexMap u) (P.vertexMap v) →
      (links H.src H.dst).Reachable u v := by
  induction chain with
  | refl => exact fun _ _ h => h
  | step C _ ih => exact fun u v h => ih u v (C.lift_reachable _ _ h)

/-- Old and new peripheral classes correspond up to conjugacy even
when the old stem is chosen independently of the unfolding. -/
theorem Unfolding.lift_circuit {H G : PeripheralGraph w} {P : Projection H G}
    (chain : Unfolding P) (u : H.V) (s : H.Visit) (n : ℕ) (closed : H.next^[n] s = s)
    {p : Word G.E'} (first : Trace G.src G.dst (P.vertexMap u) p (G.vertex (P.visitMap s))) :
    ∃ q : Word H.E', ∃ second : Trace H.src H.dst u q (H.vertex s), ∃ c : G.loopGroup (P.vertexMap u),
      G.basedCircuit (P.vertexMap u) (P.visitMap s) n (P.visit_closed s n closed) first =
        c * P.loopMap u (H.basedCircuit u s n closed second) * c⁻¹ := by
  have old : (links G.src G.dst).Reachable (P.vertexMap u) (P.vertexMap (H.vertex s)) := by
    rw [P.vertex]
    exact WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes.connected G.src G.dst id ⟨p,first,rfl⟩
  obtain ⟨q,second⟩ := trace_of_reachable H.src H.dst (chain.lift_reachable u (H.vertex s) old)
  refine ⟨q,second,?_⟩
  rw [P.basedCircuit_map]
  exact G.basedCircuit_conjugate (P.vertexMap u) (P.visitMap s) n (P.visit_closed s n closed) first
    (P.map_stem second)

/-- A finite unfolding retaining the edge defect, based loop groups,
and all turn degrees, with every Whitehead component cut-free. -/
theorem unfold_with_basing [Fintype I] (G : PeripheralGraph w) (read : G.EdgesRead) :
    ∃ H : PeripheralGraph w, ∃ P : Projection H G, Unfolding P ∧ P.PreservesLoops ∧ H.EdgesRead ∧
      (∀ v, (H.localPiece v).DeletionConnected) ∧
      (∀ t : Tag w, Nat.card {v : H.V // t ∈ H.used v} = Nat.card {v : G.V // t ∈ G.used v}) ∧
      (Nat.card H.E' : ℤ) - Nat.card H.V = (Nat.card G.E' : ℤ) - Nat.card G.V := by
  obtain ⟨H,P,chain,reads,deletion,counts,χ⟩ := G.unfold_with_phase_counts read
  exact ⟨H,P,chain,chain.preservesLoops,reads,deletion,counts,χ⟩

end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

namespace WellNestedWordProblem.RelativeSurfaceMaps.Relative.FreePairFamily

open WellNestedWordProblem.RelativeSurfaceMaps WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph
open WellNestedWordProblem.GraphPair WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Spanning WellNestedWordProblem.SurfaceGraph.Polygon

/-- Apply the finite unfolding to the leafless cores of the
competitor, with their original peripheral markings and defect. -/
theorem unfold_prescribed_cores {I E : Type} [Fintype I] [Finite E] [DecidableEq E]
    {target : I → FreeGroup E} (S : FreePairFamily target) (word : I → Word E)
    (reads : ∀ i, FreeGroup.mk (word i) = target i) (live : ∀ i, ¬ IsOfFinOrder (target i))
    (reduced : ∀ i, FreeGroup.IsCyclicallyReduced (word i)) (nonempty : ∀ i, word i ≠ []) :
    ∃ G H : PeripheralGraph word, ∃ P : Projection H G,
      Folded G.src G.dst G.label ∧ Unfolding P ∧ P.PreservesLoops ∧ H.EdgesRead ∧
      (∀ v, (H.localPiece v).DeletionConnected) ∧
      (∀ t : Tag word, Nat.card {v : H.V // t ∈ H.used v} = S.sheets) ∧
      (Nat.card H.E' : ℤ) - Nat.card H.V = S.defect := by
  obtain ⟨M,marked,leafless,eq⟩ := S.prescribed_cores word reads reduced nonempty
  let tracks (p : S.Parts) := PhaseTracks.ofLoops (S.map p) word (M p) (marked p)
  let G := markedGraph tracks reads live
  obtain ⟨H,P,chain,loops,used,deletion,counts,χ⟩ :=
    G.unfold_with_basing (marked_traversed tracks reads live leafless)
  exact ⟨G,H,P,marked_folded tracks reads live,chain,loops,used,deletion,
    fun t => (counts t).trans (marked_count tracks reads live t),
    χ.trans (marked_defect tracks reads live eq)⟩

end WellNestedWordProblem.RelativeSurfaceMaps.Relative.FreePairFamily

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Projection.basedCircuit_map
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Unfolding.lift_circuit
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.unfold_with_basing

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.Relative.FreePairFamily.unfold_prescribed_cores

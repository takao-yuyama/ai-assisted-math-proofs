import WellNestedWordProblem.RelativeSurfaceMaps.CircuitEnumeration
import WellNestedWordProblem.RelativeSurfaceMaps.LoopBasis

/-! Transport relative free indecomposability of the marked pair
through the actual loop-group isomorphism of an unfolding. -/

namespace WellNestedWordProblem.GraphPair.Whitehead

theorem HasFreeSplitting.of_conjugate_equiv {J X Y : Type}
    {u : Multiword J X} {v : Multiword J Y} (f : FreeGroup X ≃* FreeGroup Y)
    (mark : ∀ j, ∃ c : FreeGroup Y, f (eval (u j)) = c * eval (v j) * c⁻¹)
    (split : HasFreeSplitting v) : HasFreeSplitting u := by
  obtain ⟨A,B,gA,gB,nA,nB,s,ports⟩ := split
  refine ⟨A,B,gA,gB,nA,nB,f.trans s, fun j => ?_⟩
  obtain ⟨c,read⟩ := mark j
  obtain ⟨d,inside⟩ := ports j
  refine ⟨s c * d, ?_⟩
  have eq : (s c * d)⁻¹ * (f.trans s) (eval (u j)) * (s c * d) =
      d⁻¹ * s (eval (v j)) * d := by
    simp only [MulEquiv.trans_apply, read, map_mul, map_inv]
    group
  rw [eq]
  exact inside

end WellNestedWordProblem.GraphPair.Whitehead

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

open Function WellNestedWordProblem.GraphPair.Whitehead
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E J : Type} {w : Multiword I E} {G H : PeripheralGraph w}

namespace CircuitMarking

variable (mark : CircuitMarking G J)

theorem tree_circuit (t : Choice G.src G.dst) {b : G.V} (root : t.tree.root = b) (j : J) :
    ∃ q : Word G.E', ∃ path : Trace G.src G.dst b q (mark.vertex j),
      G.basedCircuit b (mark.start j) (mark.length j) (mark.closed j) path =
        G.loopBasis t root (WellNestedWordProblem.GraphPair.Whitehead.eval (contract t (mark.word j))) := by
  obtain ⟨q,path,read⟩ := G.tree_stem (v := mark.vertex j) t root
  refine ⟨q,path,Subtype.ext ?_⟩
  change value FreeGroup.of q * value FreeGroup.of (mark.word j) * (value FreeGroup.of q)⁻¹ = _
  rw [read,G.loopBasis_trace t root (mark.trace j)]

private theorem lift_at {P : Projection H G} (chain : Unfolding P) (b : H.V)
    (s : H.Visit) (r : G.Visit) (align : P.visitMap s = r) (n : ℕ)
    (closed : H.next^[n] s = s) (closedOld : G.next^[n] r = r) {p : Word G.E'}
    (path : Trace G.src G.dst (P.vertexMap b) p (G.vertex r)) :
    ∃ q : Word H.E', ∃ stem : Trace H.src H.dst b q (H.vertex s),
    ∃ c : G.loopGroup (P.vertexMap b),
      G.basedCircuit (P.vertexMap b) r n closedOld path =
        c * P.loopMap b (H.basedCircuit b s n closed stem) * c⁻¹ := by
  subst r
  exact chain.lift_circuit b s n closed path

/-- The tree-coordinate presentations before and after unfolding
identify each marked circuit up to conjugacy. -/
theorem lift_conjugates {P : Projection H G} (chain : Unfolding P)
    (t : Choice G.src G.dst) (s : Choice H.src H.dst)
    (root : t.tree.root = P.vertexMap s.tree.root) (bij : Function.Bijective (P.loopMap s.tree.root)) :
    ∃ f : FreeGroup (NonTree t) ≃* FreeGroup (NonTree s),
      ∀ j, ∃ c : FreeGroup (NonTree s), f (WellNestedWordProblem.GraphPair.Whitehead.eval (contract t (mark.word j))) =
        c * WellNestedWordProblem.GraphPair.Whitehead.eval (contract s ((mark.lift P).word j)) * c⁻¹ := by
  let cover := MulEquiv.ofBijective (P.loopMap s.tree.root) bij
  let oldBasis := G.loopBasis t root
  let newBasis := H.loopBasis s rfl
  let marked := mark.lift P
  let replacement := newBasis.trans cover
  refine ⟨oldBasis.trans replacement.symm, fun j => ?_⟩
  obtain ⟨p,path,oldClass⟩ := mark.tree_circuit t root j
  obtain ⟨_,stem,c,oldToNew⟩ :=
    lift_at chain s.tree.root (marked.start j) (mark.start j) (mark.lift_start P j)
      (marked.length j) (marked.closed j) (mark.closed j) path
  obtain ⟨_,chosen,newClass⟩ := marked.tree_circuit s rfl j
  obtain ⟨d,newToTree⟩ :=
    H.basedCircuit_conjugate s.tree.root (marked.start j) (marked.length j) (marked.closed j) stem chosen
  let old : FreeGroup (NonTree t) := WellNestedWordProblem.GraphPair.Whitehead.eval (contract t (mark.word j))
  let new : FreeGroup (NonTree s) := WellNestedWordProblem.GraphPair.Whitehead.eval (contract s (marked.word j))
  have image : cover (H.basedCircuit s.tree.root (marked.start j) (marked.length j)
      (marked.closed j) stem) = cover d * replacement new * (cover d)⁻¹ := by
    simp only [newToTree,newClass,map_mul,map_inv,replacement,MulEquiv.trans_apply,newBasis,new]
  have align : oldBasis old = (c * cover d) * replacement new * (c * cover d)⁻¹ := calc
    oldBasis old = G.basedCircuit (P.vertexMap s.tree.root) (mark.start j) (mark.length j)
        (mark.closed j) path := oldClass.symm
    _ = c * cover (H.basedCircuit s.tree.root (marked.start j) (marked.length j)
        (marked.closed j) stem) * c⁻¹ := oldToNew
    _ = _ := by rw [image]; group
  refine ⟨replacement.symm (c * cover d), ?_⟩
  have moved := congrArg replacement.symm align
  simpa only [MulEquiv.trans_apply, map_mul, map_inv, MulEquiv.symm_apply_apply] using moved

theorem lift_nonsplit {P : Projection H G} (chain : Unfolding P)
    (t : Choice G.src G.dst) (s : Choice H.src H.dst)
    (root : t.tree.root = P.vertexMap s.tree.root) (bij : Function.Bijective (P.loopMap s.tree.root))
    (irreducible : ¬ HasFreeSplitting (fun j => contract t (mark.word j))) :
    ¬ HasFreeSplitting (fun j => contract s ((mark.lift P).word j)) := by
  obtain ⟨changeBasis,matching⟩ := mark.lift_conjugates chain t s root bij
  exact fun split => irreducible (HasFreeSplitting.of_conjugate_equiv changeBasis matching split)

end CircuitMarking
end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.CircuitMarking.lift_nonsplit

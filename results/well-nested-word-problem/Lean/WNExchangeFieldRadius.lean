import WNExchangeChainRadius
import WNExchangeDonorModel

/-! Every coefficient of the canonical reduced equation has a uniform
spelling of length at most a grammar constant times the input radius. -/
namespace WellNestedWordProblem.Exchange.FieldRadius
open WellNestedWordProblem.Exchange.ChainRadius WellNestedWordProblem.Exchange.OriginalSwitches WellNestedWordProblem.Exchange.Runs WellNestedWordProblem.Exchange.PaddedModel WellNestedWordProblem.Exchange.RenderedFamily
open WellNestedWordProblem.Exchange.FieldModel WellNestedWordProblem.Exchange.FieldRectangle WellNestedWordProblem.Exchange.GrammarStep WellNestedWordProblem.Exchange.ColumnProduct WellNestedWordProblem.Exchange.NormalizedReduction
open WellNestedWordProblem.Exchange.Radius
variable {G T H : Type} [Group G] {e : T→G}

theorem bounds_of_flat {d n : Nat} (pre : List (Letter (H→G))) (p : Pick (H→G)) (ps : List (Pick (H→G)))
    (len : (letters (flatten ⟨pre,p::ps⟩)).length≤d)
    (ok : ∀a∈letters (flatten ⟨pre,p::ps⟩),Uniform e n a.1) :
    pre.length≤d ∧ (∀a∈pre,Uniform e n a.1) ∧ pieces e d n p ∧ (∀t∈ps,pieces e d n t) := by
  rw [flat_letters] at len ok
  have each (q : Pick (H→G)) (mem : q ∈ p::ps) : pieces e d n q := by
    have member (x : Letter (H→G)) (hx : x ∈ q.1::q.2) : Uniform e n x.1 :=
      ok x (List.mem_append_right _ (List.mem_flatMap.mpr ⟨q,mem,hx⟩))
    obtain ⟨L,R,shape⟩ := List.append_of_mem mem
    have sz := len
    rw [shape,List.flatMap_append] at sz
    simp only [List.flatMap_cons,List.length_append,List.length_cons] at sz
    exact ⟨member q.1 (by simp),by omega,fun x hx => member x (by simp [hx])⟩
  refine ⟨?_,fun z hz => ok z (List.mem_append_left _ hz),each _ (by simp),fun t ht => each t (by simp [ht])⟩
  simp only [List.length_append] at len; omega

variable {d n : Nat} {sg : Fin d→Bool} {g : Grid d sg} {X Y : Type}

def scale (g : Grid d sg) := (10*d+10)*(g.m+1)

theorem reduced (V : Values g G H X Y) (mark : T) (ok : Bounded V e n)
    (k : Col g) (j : Node g) (s : Slice k) (J : Finset (Fin d)) :
    let M := model V e mark n
    let W' := W g H X Y k j
    ∀ (pre : List (Letter (W'→G))) (p : Pick (W'→G)) (ps : List (Pick (W'→G))),
    flatten ⟨pre,p::ps⟩=WellNestedWordProblem.Exchange.GrammarStep.jobs M k j J →
    All e (scale g*n) (computed (lmul M s) (rmul M s) (base M k) (u M j) (v M j) (u' M j) (v' M j) pre p ps) := by
  intro M W' pre p ps shape
  have inc : n≤(g.m+1)*n := by rw [Nat.add_mul]; omega
  have small (z : W'→G) (hz : Uniform e n z) := mono hz inc
  have size (ls : List (Col g)) (sz : ls.length≤g.m) (fn : Col g→G) (r : ∀c∈ls,Radius e n (fn c)) :
      Radius e ((g.m+1)*n) (ls.map fn).prod := by
    have bound := WellNestedWordProblem.Exchange.Radius.product ls fn (fun _ => n) r
    simp only [List.map_const',List.sum_replicate_nat] at bound
    exact bound.mono (Nat.mul_le_mul_right n (by omega))
  have frozen_ (ls : List (Col g)) (sz : ls.length≤g.m) (a : W') :
      Radius e ((g.m+1)*n) (ls.map (frozen k M.change a.1.2.1)).prod := by
    apply size ls sz
    intro c _
    unfold frozen; split
    next => exact ok.change _ _
    next => exact (Radius.one e).mono (Nat.zero_le _)
  have len := congrArg List.length s.shape
  simp only [List.length_finRange,List.length_append,List.length_cons] at len
  have left : Uniform e ((g.m+1)*n) (lmul M s : W'→G) := fun a => frozen_ s.before (by omega) a
  have right : Uniform e ((g.m+1)*n) (rmul M s : W'→G) := fun a => frozen_ s.after_ (by omega) a
  have full : Uniform e ((g.m+1)*n) (base M k : W'→G) := by
    intro a
    apply size (List.finRange g.m) (by simp)
    intro j _; exact ok.change _ _
  have words : letters (flatten ⟨pre,p::ps⟩)=(List.finRange d).map (fun z => (fun x : W' => V.coeff x.1.1 z,sg z)) := by
    rw [shape]
    simp [letters,WellNestedWordProblem.Exchange.GrammarStep.jobs,WellNestedWordProblem.Exchange.CornerNode.jobs,List.map_map,Function.comp_def,M,model]
    intro a; rfl
  have simple (q : Letter (W'→G)) (hq : q∈letters (flatten ⟨pre,p::ps⟩)) : Uniform e ((g.m+1)*n) q.1 := by
    rw [words] at hq
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hq
    exact small _ (fun a => ok.coeff _ _)
  obtain ⟨lo,psmall,first,last⟩ := bounds_of_flat (d:=d) pre p ps (by simp [words]) simple
  have res := computed_bound left right (small (u M j) (fun w => (ok.aux j w.2.2.1).1))
    (small (v M j) (fun w => (ok.aux j w.2.2.1).2)) (small (u' M j) (fun w => (ok.aux j w.2.2.2).1))
    (small (v' M j) (fun w => (ok.aux j w.2.2.2).2)) full pre p ps lo psmall first last
  simpa only [scale,Nat.mul_assoc] using res

#print axioms reduced
end WellNestedWordProblem.Exchange.FieldRadius

import WellNestedWordProblem.MalnormalSpecialQuotients.OrderedTransverseCuts
import WellNestedWordProblem.MalnormalSpecialQuotients.TransverseWordCrossings
import WNGeometryGeodesicEdgeCheckpoints

/-! Every word geodesic visits the bounded neighbourhoods of
the edge cosets in the order of the tree geodesic. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open SimpleGraph WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Transverse
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] Electric.Combing.toGroup

noncomputable section

variable {G T V : Type} [GroupLaw G] [MulAction G V] {ev : T → G} {X : SimpleGraph V}
variable (moves : ∀ (g : G) {x y : V},X.Adj x y → X.Adj (g • x) (g • y))

private theorem before_first_false {f : ℕ → Bool} (ex : ∃ i,f i=false)
    {i : ℕ} (earlier : i<Nat.find ex) : f i=true := by
  cases e : f i
  · exact (Nat.find_min ex earlier e).elim
  · rfl

theorem ordered_visits_to_edge_transporters (tree : X.IsTree) (m : Marking ev) (base : V) (e : X.Dart)
    (one : ∀ d : X.Dart,(edgeTransporters moves e d).Nonempty) :
    ∃ M,∀ (p : Arc (wordDistance m))
      (q : X.Walk (p.first • base) (p.last • base)),q.IsPath →
      ∃ t : ℕ → ℕ,t 0=0 ∧
        (∀ i<q.darts.length,t i≤t (i+1)) ∧ (∀ i≤q.darts.length,t i≤p.n) ∧
        ∀ (i : ℕ) (hi : i<q.darts.length),
          NearSet (wordDistance m) (edgeTransporters moves e q.darts[i]) (p.v (t (i+1))) M := by
  classical
  obtain ⟨M,local_bound⟩ := transverse_unit_crossings_have_near_transporters moves tree m base e
  refine ⟨M,?_⟩
  intro p q simple
  let cut (i : Fin q.darts.length) (j : ℕ) := transverseSign q.darts[i.val] (p.v j • base)
  have start (i : Fin q.darts.length) : cut i 0=true :=
    (forward_darts_read_tree_path tree q simple q.darts[i.val] (List.getElem_mem i.isLt)).1
  have finish (i : Fin q.darts.length) : cut i p.n=false :=
    (forward_darts_read_tree_path tree q simple q.darts[i.val] (List.getElem_mem i.isLt)).2
  let ex (i : Fin q.darts.length) : ∃ j,cut i j=false := ⟨p.n,finish i⟩
  let t' (i : Fin q.darts.length) := Nat.find (ex i)
  have before (i : Fin q.darts.length) (j : ℕ) (earlier : j<t' i) : cut i j=true :=
    before_first_false (ex i) earlier
  have atTime (i : Fin q.darts.length) : cut i (t' i)=false := Nat.find_spec (ex i)
  have valid (i : Fin q.darts.length) : t' i≤p.n := Nat.find_min' (ex i) (finish i)
  have positive (i : Fin q.darts.length) : 0<t' i := by
    by_contra! small
    have eq : t' i=0 := by omega
    have read := atTime i
    rw [eq,start] at read
    contradiction
  have increasing (i j : Fin q.darts.length) (strict : i.val<j.val) : t' i≤t' j := by
    by_contra! bad
    have implication := (List.pairwise_iff_getElem.mp (path_darts_forward_sides_nested tree q simple))
      i.val j.val i.isLt j.isLt strict (p.v (t' j) • base) (before i _ bad)
    change cut j (t' j)=true at implication
    rw [atTime] at implication
    contradiction
  let time : ℕ → ℕ
    | 0 => 0
    | i+1 => if h : i<q.darts.length then t' ⟨i,h⟩ else p.n
  have at_i (i : ℕ) (hi : i<q.darts.length) : time (i+1)=t' ⟨i,hi⟩ := dite_eq_left hi
  refine ⟨time,rfl,?_,?_,?_⟩
  · intro i hi
    cases i with
    | zero => exact Nat.zero_le _
    | succ j =>
      rw [at_i j (by omega),at_i (j+1) hi]
      exact increasing _ _ (by simp)
  · intro i hi
    cases i with
    | zero => exact Nat.zero_le _
    | succ j =>
      rw [at_i j (by omega)]
      exact valid _
  · intro i hi
    let j : Fin q.darts.length := ⟨i,hi⟩
    have pos := positive j
    have fin := valid j
    have small : t' j-1≤t' j := Nat.sub_le ..
    have d := (p.iso (t' j-1) (t' j) small fin)
    have unit : (wordDistance m).d (p.v (t' j)) (p.v (t' j-1))=1 := by
      rw [(wordDistance m).symm,d];omega
    have pre := before j (t' j-1) (by omega)
    have post := atTime j
    have dif : transverseSign q.darts[i] (p.v (t' j) • base)≠
        transverseSign q.darts[i] (p.v (t' j-1) • base) := by
      change cut j (t' j)≠cut j (t' j-1)
      rw [post,pre]
      decide
    rw [at_i i hi]
    exact local_bound q.darts[i] (one _) _ _ unit dif

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.ordered_visits_to_edge_transporters

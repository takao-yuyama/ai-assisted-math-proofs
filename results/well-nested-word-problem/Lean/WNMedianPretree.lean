import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Set.Card

/-! The adjacency graph of a median pretree is a forest. Its components
are exactly the classes of the finite-interval relation. -/
namespace WellNestedWordProblem.Pretree

open Set SimpleGraph

structure MedianPretree (V : Type*) where
  interval : V → V → Set V
  left (a b : V) : a ∈ interval a b
  symm (a b : V) : interval a b = interval b a
  antisymm {a b c : V} : b ∈ interval a c → c ∈ interval a b → b = c
  linear {a b c d : V} : c ∈ interval a b → d ∈ interval a b →
    c ∈ interval a d ∨ d ∈ interval a c
  split {a b c : V} : b ∈ interval a c → interval a c = interval a b ∪ interval b c
  median (a b c : V) : ∃ m ∈ interval a b, m ∈ interval b c ∧ m ∈ interval a c

namespace MedianPretree

variable {V : Type*} (T : MedianPretree V)

theorem right (a b : V) : b ∈ T.interval a b :=
  T.symm b a ▸ T.left b a

@[simp] theorem interval_self (a : V) : T.interval a a = {a} := by
  ext v
  constructor
  · intro h
    exact T.antisymm h (T.left a v)
  · intro h
    have eq : v = a := h
    subst v
    exact T.left a a

theorem initial_subset {a b c : V} (h : b ∈ T.interval a c) : T.interval a b ⊆ T.interval a c :=
  T.split h ▸ subset_union_left

theorem terminal_subset {a b c : V} (h : b ∈ T.interval a c) : T.interval b c ⊆ T.interval a c :=
  T.split h ▸ subset_union_right

theorem initial_ssubset {a b c : V} (h : b ∈ T.interval a c) (ne : b ≠ c) :
    T.interval a b ⊂ T.interval a c :=
  ssubset_of_subset_of_ne (T.initial_subset h) (fun eq => ne (T.antisymm h (eq ▸ T.right a c)))

theorem terminal_ssubset {a b c : V} (h : b ∈ T.interval a c) (ne : b ≠ a) :
    T.interval b c ⊂ T.interval a c := by
  rw [T.symm b c, T.symm a c]
  exact T.initial_ssubset (T.symm a c ▸ h) ne

theorem triangle (a b c : V) : T.interval a c ⊆ T.interval a b ∪ T.interval b c := by
  obtain ⟨m, ab, bc, ac⟩ := T.median a b c
  rw [T.split ac]
  exact union_subset_union (T.initial_subset ab) (T.terminal_subset bc)

def finiteInterval : Setoid V where
  r a b := (T.interval a b).Finite
  iseqv := ⟨fun a => T.interval_self a ▸ finite_singleton a,
    fun {a b} h => T.symm a b ▸ h,
    fun {a b c} first last => (first.union last).subset (T.triangle a b c)⟩

/-- The two ends of an edge are the only points of its interval. -/
def graph : SimpleGraph V where
  Adj a b := a ≠ b ∧ T.interval a b ⊆ {a, b}
  symm := ⟨by
    intro a b hab
    refine ⟨hab.1.symm, ?_⟩
    rw [T.symm b a]
    simpa only [pair_comm] using hab.2⟩
  loopless := ⟨fun a h => h.1 rfl⟩

private theorem comparable_edge (o : V) {u v : V} (edge : T.graph.Adj u v) :
    u ∈ T.interval o v ∨ v ∈ T.interval o u := by
  obtain ⟨m, ou, uv, ov⟩ := T.median o u v
  rcases edge.2 uv with (eq : m = u) | (eq : m = v)
  · exact Or.inl (eq ▸ ov)
  · exact Or.inr (eq ▸ ou)

private theorem side_of_other_edge {x y u v : V} (base : T.graph.Adj x y)
    (edge : T.graph.Adj u v) (other : s(u, v) ≠ s(x, y)) :
    (y ∈ T.interval x u ↔ y ∈ T.interval x v) := by
  have ordered {u v : V} (edge : T.graph.Adj u v)
      (other : s(u, v) ≠ s(x, y)) (uv : u ∈ T.interval x v) :
      (y ∈ T.interval x u ↔ y ∈ T.interval x v) := by
    rw [T.split uv]
    refine ⟨Or.inl, ?_⟩
    rintro (inside | new)
    · exact inside
    · rcases edge.2 new with (eq : y = u) | (eq : y = v)
      · exact eq ▸ T.right x u
      · exfalso
        have xu : u = x := (base.2 (eq.symm ▸ uv)).resolve_right (fun equal => edge.1 (equal.trans eq))
        exact other (by rw [xu, ← eq])
  rcases T.comparable_edge x edge with inside | inside
  · exact ordered edge other inside
  · exact (ordered edge.symm (by rwa [← Sym2.eq_swap (a := u)]) inside).symm

private theorem stays_on_side {x y u v : V} (base : T.graph.Adj x y)
    (w : T.graph.Walk u v) (avoid : s(x, y) ∉ w.edges) :
    (y ∈ T.interval x u ↔ y ∈ T.interval x v) := by
  induction w with
  | nil => exact Iff.rfl
  | @cons u v w edge rest ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at avoid
    exact (T.side_of_other_edge base edge (Ne.symm avoid.1)).trans (ih avoid.2)

theorem graph_acyclic : T.graph.IsAcyclic := by
  apply SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mpr
  intro x y edge
  apply SimpleGraph.isBridge_iff_forall_walk_mem_edges.mpr
  intro walk
  by_contra outside
  have impossible := (T.stays_on_side edge walk outside).mpr (T.right x y)
  rw [T.interval_self] at impossible
  exact edge.1 (show y = x from impossible).symm

private theorem reachable_of_finite (a b : V) (small : (T.interval a b).Finite) :
    T.graph.Reachable a b := by
  classical
  let n := (T.interval a b).ncard
  have traverse : ∀ n : ℕ, ∀ a b : V, (T.interval a b).ncard = n →
      (T.interval a b).Finite → T.graph.Reachable a b := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a b size fin
      by_cases eq : a = b
      · exact eq ▸ Reachable.refl _
      by_cases edge : T.interval a b ⊆ {a, b}
      · exact Adj.reachable (show T.graph.Adj a b from ⟨eq, edge⟩)
      obtain ⟨c, inside, away⟩ := not_subset.mp edge
      have ca : c ≠ a := fun e => away (Or.inl e)
      have cb : c ≠ b := fun e => away (Or.inr e)
      have left := T.initial_ssubset inside cb
      have right := T.terminal_ssubset inside ca
      have walkA := ih _ ((Set.ncard_lt_ncard left fin).trans_eq size) a c rfl (fin.subset left.le)
      have walkB := ih _ ((Set.ncard_lt_ncard right fin).trans_eq size) c b rfl (fin.subset right.le)
      exact walkA.trans walkB
  exact traverse n a b rfl small

theorem reachable_iff_finite_interval (a b : V) :
    T.graph.Reachable a b ↔ (T.interval a b).Finite := by
  refine ⟨?_, T.reachable_of_finite a b⟩
  rintro ⟨walk⟩
  induction walk with
  | nil =>
    rw [T.interval_self]
    exact finite_singleton _
  | cons first rest ih =>
    exact (((finite_singleton _).insert _).subset first.2 |>.union ih).subset (T.triangle _ _ _)

theorem finite_interval_class_isTree (a : V) :
    (T.graph.induce {b | (T.interval a b).Finite}).IsTree := by
  let C := T.graph.connectedComponentMk a
  have same : C.supp = {b | (T.interval a b).Finite} := by
    ext b
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq,
      SimpleGraph.reachable_comm, T.reachable_iff_finite_interval]
    rfl
  rw [← same]
  exact ⟨C.connected_toSimpleGraph, T.graph_acyclic.induce C.supp⟩

#print axioms graph_acyclic
#print axioms reachable_iff_finite_interval
#print axioms finite_interval_class_isTree

end MedianPretree
end WellNestedWordProblem.Pretree

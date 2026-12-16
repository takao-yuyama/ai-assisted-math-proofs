import Std

/-! Bottom-up bookkeeping for cutting a marked derivation tree into clusters.
A frontier hole is the root of a cluster already cut off below the open part. -/
namespace WellNestedWordProblem.AmenableBlockClusters

structure Counts where
  pending : Nat
  frontier : Nat
  good : Nat
  bad : Nat
  usedHoles : Nat
  total : Nat
deriving Repr

def Counts.valid (q : Counts) (upper : Nat) : Prop :=
  q.frontier + q.usedHoles = q.good + q.bad ∧
  3 * q.bad ≤ q.usedHoles ∧
  q.total ≤ q.pending + upper * (q.good + q.bad)

def empty : Counts := ⟨0, 0, 0, 0, 0, 0⟩

def join (s t : Counts) : Counts :=
  ⟨s.pending + t.pending, s.frontier + t.frontier, s.good + t.good,
    s.bad + t.bad, s.usedHoles + t.usedHoles, s.total + t.total⟩

def children : List Counts → Counts
  | [] => empty
  | t :: ts => join t (children ts)

def addMarks (q : Counts) (n : Nat) : Counts :=
  {q with pending := q.pending + n, total := q.total + n}

def close (q : Counts) : Counts :=
  if q.frontier ≤ 2 then
    ⟨0, 1, q.good + 1, q.bad, q.usedHoles + q.frontier, q.total⟩
  else
    ⟨0, 1, q.good, q.bad + 1, q.usedHoles + q.frontier, q.total⟩

def process (minimum marks : Nat) (xs : List Counts) : Counts :=
  let q := addMarks (children xs) marks
  if minimum ≤ q.pending then close q else q

private theorem valid_join {s t : Counts} {u : Nat} (hs : s.valid u) (ht : t.valid u) :
    (join s t).valid u := by
  rcases hs with ⟨hs1, hs2, hs3⟩
  rcases ht with ⟨ht1, ht2, ht3⟩
  have hm : u * (s.good + t.good + (s.bad + t.bad)) =
          u * (s.good + s.bad) + u * (t.good + t.bad) := by
    rw [← Nat.mul_add u]
    congr 1
    omega
  simp only [Counts.valid, join, hm]
  omega

private theorem children_valid {u : Nat} (xs : List Counts)
    (h : ∀ x ∈ xs, x.valid u) : (children xs).valid u := by
  induction xs with
  | nil => simp [children, empty, Counts.valid]
  | cons x xs ih =>
    exact valid_join (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

private theorem children_pending {m : Nat} (xs : List Counts)
    (h : ∀ x ∈ xs, x.pending < m) :
    (children xs).pending ≤ xs.length * (m - 1) := by
  induction xs with
  | nil => simp [children, empty]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih fun y hy => h y (by simp [hy])
    simp only [children, join, List.length_cons, Nat.succ_mul]
    omega

private theorem add_valid {u : Nat} {q : Counts} (hq : q.valid u) (n : Nat) :
    (addMarks q n).valid u := by
  rcases hq with ⟨a, b, c⟩
  simp only [Counts.valid, addMarks]
  omega

private theorem close_valid {q : Counts} {u : Nat} (hq : q.valid u) (hu : q.pending ≤ u) :
    (close q).valid u := by
  rcases hq with ⟨a, b, c⟩
  have hm : u * (q.good + 1 + q.bad) = u * (q.good + q.bad) + u := by
    rw [← Nat.mul_succ]
    congr 1
    omega
  have hn : u * (q.good + (q.bad + 1)) = u * (q.good + q.bad) + u := by
    rw [← Nat.add_assoc, Nat.mul_succ]
  unfold close
  split <;> simp only [Counts.valid, hm, hn, Nat.zero_add] <;> omega

/-- The transition for an arbitrary node of bounded arity. This includes
zero-mark leaves and long unmarked chains. Its total field counts each mark once. -/
theorem node_certified {m b a n : Nat} (hm : 0 < m) (hn : n ≤ a)
    (xs : List Counts) (hb : xs.length ≤ b)
    (hc : ∀ x ∈ xs, x.valid (b * (m - 1) + a) ∧ x.pending < m) :
    let r := process m n xs
    r.valid (b * (m - 1) + a) ∧ r.pending < m ∧ r.total = (children xs).total + n := by
  let q := addMarks (children xs) n
  have hv : q.valid (b * (m - 1) + a) :=
    add_valid (children_valid xs fun x hx => (hc x hx).1) n
  have hp := children_pending xs fun x hx => (hc x hx).2
  have hbound := Nat.mul_le_mul_right (m - 1) hb
  have hu : q.pending ≤ b * (m - 1) + a := by
    dsimp [q, addMarks]
    omega
  change (if m ≤ q.pending then close q else q).valid _ ∧ _
  by_cases hcut : m ≤ q.pending
  · simp only [process, show addMarks (children xs) n = q from rfl, hcut, ite_true]
    refine ⟨close_valid hv hu, ?_, ?_⟩
    · unfold close
      split <;> exact hm
    · unfold close
      split <;> rfl
  · simp only [process, show addMarks (children xs) n = q from rfl, hcut, ite_false]
    exact ⟨hv, by omega, rfl⟩

/-- Counting completed clusters already suffices. The possibly incomplete
root is accounted for by the pending term in the second inequality. -/
theorem many_good {r : Counts} {u m : Nat} (hv : r.valid u) (h : r.pending < m) :
    2 * (r.good + r.bad) ≤ 3 * r.good ∧
    r.total ≤ (m - 1) + u * (r.good + r.bad) := by
  rcases hv with ⟨h1, h2, h3⟩
  omega

/-- Nodes with fewer children are padded with zero-mark leaves. -/
inductive MarkTree (arity localBound : Nat) where
  | leaf (marks : Fin (localBound + 1))
  | node (marks : Fin (localBound + 1)) (child : Fin arity → MarkTree arity localBound)

def summarize {b a : Nat} (m : Nat) : MarkTree b a → Counts
  | .leaf n => process m n []
  | .node n child => process m n ((List.finRange b).map fun i => summarize m (child i))

def markCount {b a : Nat} : MarkTree b a → Nat
  | .leaf n => n.val
  | .node n child => ((List.finRange b).map fun i => markCount (child i)).sum + n.val

private theorem children_total (xs : List Counts) :
    (children xs).total = (xs.map Counts.total).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [children, join, ih]

/-- Every finite marked tree has the stated supply of complete good
clusters. All constants depend only on the local bounds and chosen threshold. -/
theorem every_tree {b a m : Nat} (hm : 0 < m) (t : MarkTree b a) :
    let r := summarize m t
    r.valid (b * (m - 1) + a) ∧ r.pending < m ∧ r.total = markCount t := by
  induction t with
  | leaf n =>
    have hn : n.val ≤ a := by omega
    have hh := node_certified (b := b) hm hn [] (by simp) (by simp)
    simpa [summarize, markCount, children, empty] using hh
  | node n child ih =>
    have hn : n.val ≤ a := by omega
    let xs := (List.finRange b).map fun i => summarize m (child i)
    have hsize : xs.length ≤ b := by simp [xs]
    have hin : ∀ x ∈ xs, x.valid (b * (m - 1) + a) ∧ x.pending < m := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      exact ⟨(ih i).1, (ih i).2.1⟩
    obtain ⟨hv, hp, ht⟩ := node_certified hm hn xs hsize hin
    refine ⟨hv, hp, ?_⟩
    change (process m n.val xs).total = _
    rw [ht, children_total]
    simp only [xs, List.map_map, markCount]
    congr 2
    exact List.map_congr_left fun i _ => (ih i).2.2

/-- Each slot which contains a block start but cuts off the block at its
right end can account for just one such start. Adjacent or empty slots are
allowed. Intervals are half-open and the block with index j starts at j*d. -/
theorem some_whole_block {d : Nat} (marks : List Nat) (slots : List (Nat × Nat))
    (distinct : marks.Nodup) (more : slots.length < marks.length)
    (cover : ∀ j ∈ marks, ∃ s ∈ slots, s.1 ≤ j * d ∧ j * d < s.2) :
    ∃ j ∈ marks, ∃ s ∈ slots, s.1 ≤ j * d ∧ (j+1) * d ≤ s.2 := by
  classical
  apply Classical.byContradiction
  intro no
  have incl : marks ⊆ slots.map (fun s => (s.2 - 1) / d) := by
    intro j hj
    obtain ⟨s, hs, hlo, hhi⟩ := cover j hj
    have hspill : s.2 < (j+1) * d := by
      apply Nat.lt_of_not_ge
      intro hn
      exact no ⟨j, hj, s, hs, hlo, hn⟩
    apply List.mem_map.mpr
    exact ⟨s, hs, Nat.div_eq_of_lt_le (by omega) (by omega)⟩
  have hcount := distinct.length_le_of_subset incl
  simp only [List.length_map] at hcount
  omega

#print axioms some_whole_block
#print axioms every_tree
#print axioms node_certified
#print axioms many_good

end WellNestedWordProblem.AmenableBlockClusters

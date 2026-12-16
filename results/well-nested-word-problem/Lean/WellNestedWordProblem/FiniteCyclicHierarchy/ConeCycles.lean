import WellNestedWordProblem.FiniteCyclicHierarchy.ConeBlocks

/-! A simple cycle in a vertex link is a simple cone. Consecutive faces
of the cone are related by the rest of the link cycle, with their common
spoke removed. -/

namespace WellNestedWordProblem.FiniteCyclicHierarchy.Complex

open SimpleGraph
variable {V : Type} (X : Complex V)

def link (x : V) : SimpleGraph V where
  Adj := X.face x
  symm := ⟨fun {_ _} h => X.rotate (X.swap h)⟩
  loopless := ⟨fun _ h => (X.side (X.rotate h)).ne rfl⟩

def coneAt {x v : V} (p : (X.link x).Walk v v) (i : Fin p.length) : X.OrderedFace :=
  X.ordered (p.adj_getVert_succ i.isLt)

private theorem linkCycle_bypass {x v : V} {p : (X.link x).Walk v v}
    (cycle : p.IsCycle) {i : ℕ} (room : i + 2 ≤ p.length) :
    (X.linkAway x (p.getVert (i + 1))).Reachable (p.getVert i) (p.getVert (i + 2)) := by
  let tail := p.drop (i + 2)
  let head := p.take i
  let q := tail.append head
  have avoided : p.getVert (i + 1) ∉ q.support := by
    intro hit
    rw [Walk.support_append, List.mem_append] at hit
    rcases hit with last | first
    · obtain ⟨n, same, hn⟩ := Walk.mem_support_iff_exists_getVert.mp last
      change (p.drop (i + 2)).getVert n = p.getVert (i + 1) at same
      rw [Walk.drop_getVert] at same
      change n ≤ (p.drop (i + 2)).length at hn
      rw [Walk.drop_length] at hn
      have eq := cycle.getVert_injOn (by change 1 ≤ i + 2 + n ∧ i + 2 + n ≤ p.length; omega)
        (by change 1 ≤ i + 1 ∧ i + 1 ≤ p.length; omega) same
      omega
    · obtain ⟨n, same, hn⟩ := Walk.mem_support_iff_exists_getVert.mp (List.mem_of_mem_tail first)
      change (p.take i).getVert n = p.getVert (i + 1) at same
      change n ≤ (p.take i).length at hn
      rw [Walk.take_length] at hn
      have le : n ≤ i := hn.trans (Nat.min_le_left ..)
      rw [Walk.take_getVert, min_eq_right le] at same
      have eq := cycle.getVert_injOn' (by change n ≤ p.length - 1; omega)
        (by change i + 1 ≤ p.length - 1; omega) same
      omega
  have transfer (e : Sym2 V) (mem : e ∈ q.edges) : e ∈ (X.linkAway x (p.getVert (i + 1))).edgeSet := by
    induction e using Sym2.inductionOn with
    | hf a b =>
      apply (X.linkAway x _).mem_edgeSet.mpr
      refine ⟨fun eq => avoided (eq ▸ q.fst_mem_support_of_mem_edges mem),
        fun eq => avoided (eq ▸ q.snd_mem_support_of_mem_edges mem), ?_⟩
      exact (X.link x).mem_edgeSet.mp (q.edges_subset_edgeSet mem)
  exact (q.transfer _ transfer).reachable.symm

theorem coneAt_succ {x v : V} {p : (X.link x).Walk v v}
    (cycle : p.IsCycle) {i : ℕ} (room : i + 1 < p.length) :
    X.cone (X.coneAt p ⟨i, by omega⟩) = X.cone (X.coneAt p ⟨i + 1, room⟩) := by
  let first := X.coneAt p ⟨i, by omega⟩
  let second := X.coneAt p ⟨i + 1, room⟩
  have path := X.linkCycle_bypass cycle (i := i) (by omega)
  have eq : X.cone (X.swapLastFace first) = X.cone second :=
    X.cone_of_linkAway (X.rotate (X.swap first.property)) second.property path
  exact (X.cone_swapLast first).symm.trans eq

/-- All the triangles in a simple cone belong to its first triangle's
cone component. -/
theorem coneAt_class {x v : V} {p : (X.link x).Walk v v} (cycle : p.IsCycle)
    (i : Fin p.length) :
    X.cone (X.coneAt p i) = X.cone (X.coneAt p ⟨0, Walk.not_nil_iff_lt_length.mp cycle.not_nil⟩) := by
  obtain ⟨i, range⟩ := i
  induction i with
  | zero => rfl
  | succ i ih => exact (X.coneAt_succ cycle range).symm.trans (ih (by omega))

end WellNestedWordProblem.FiniteCyclicHierarchy.Complex

#print axioms WellNestedWordProblem.FiniteCyclicHierarchy.Complex.coneAt_class

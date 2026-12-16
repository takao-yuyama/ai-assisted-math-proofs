import KanazawaSalvati.RankThree.Positions
import KanazawaSalvati.RankThree.ShortArcs

/-! A binary rule cuts one circular arc in the live order. -/

namespace WellNestedWordProblem.MCFG.RankThree

open Set List BigOperators

variable {N : ℕ}

private theorem fin_bounds {u : WellNestedMCFG.Word (Fin N)} (hn : u ≠ []) (hs : u.Pairwise (· < ·)) :
    ∃ l b : Fin N, l ∈ u ∧ b ∈ u ∧ l ≤ b ∧ ∀ i ∈ u, l ≤ i ∧ i ≤ b := by
  let l := u[0]'(List.length_pos_iff.mpr hn)
  let b := u[u.length-1]'(by have := List.length_pos_iff.mpr hn; omega)
  have hl : l ∈ u := List.getElem_mem _
  have hb : b ∈ u := List.getElem_mem _
  have hh i (hi : i ∈ u) : l ≤ i ∧ i ≤ b := by
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hi
    have H := List.pairwise_iff_getElem.mp hs
    constructor
    · by_cases he : j = 0
      · subst j; exact le_rfl
      · exact (H _ _ _ hj (by omega)).le
    · by_cases he : j = u.length-1
      · subst j; exact le_rfl
      · exact (H _ _ hj _ (by omega)).le
  exact ⟨l,b,hl,hb,(hh b hb).1,hh⟩

def TimeGrid.arc (g : TimeGrid N) (out : Bool) (l u : ℕ) (hlu : l ≤ u) (hu : u ≤ N) :
    CircularArc :=
  (out, Layout.ofSpans (fun _ => (g.time l,g.time u)) (fun _ => (g.time_bound (hlu.trans hu)).1)
    (fun _ => (g.time_bound hu).2) (fun _ => g.time_mono hlu hu)
    (fun i j hij => False.elim ((not_lt_of_ge (show j ≤ i by omega)) hij)))

theorem TimeGrid.arc_cover_in (g : TimeGrid N) (l u : ℕ) (hlu : l ≤ u) (hu : u ≤ N) :
    cover (g.arc false l u hlu hu).spans = Ico (g.time l) (g.time u) := by
  ext t
  rw [mem_cover]
  constructor
  · rintro ⟨i,hi⟩
    fin_cases i
    · exact hi
    · exact False.elim ((not_lt_of_ge hi.1) hi.2)
  · intro h
    exact ⟨0,h⟩

theorem TimeGrid.arc_cover_out (g : TimeGrid N) (l u : ℕ) (hlu : l ≤ u) (hu : u ≤ N) :
    cover (g.arc true l u hlu hu).spans = Ico 0 (g.time l) ∪ Ico (g.time u) 7 := by
  ext t
  rw [mem_cover]
  constructor
  · rintro ⟨i,hi⟩
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  · rintro (h | h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩

theorem TimeGrid.positions_subset (g : TimeGrid N) (w : WellNestedMCFG.Word (Fin N)) : g.positions w ⊆ Ico 0 7 := by
  rintro x ⟨i,_,h⟩
  exact ⟨(g.time_bound i.isLt.le).1.trans h.1, h.2.trans_le (g.time_bound (Nat.succ_le_of_lt i.isLt)).2⟩

theorem live_block_sectors (g : TimeGrid N) (p m q : WellNestedMCFG.Word (Fin N))
    {r : ℕ} (hp : (p ++ m ++ q).Pairwise (· < ·)) (P : Layout 7 r)
    (hP : cover P.spans = g.positions (p ++ m ++ q)) :
    ∃ ai ao : CircularArc, cover (cross P.spans ai.spans) = g.positions m ∧
      cover (cross P.spans ao.spans) = g.positions (p ++ q) := by
  by_cases hnil : m = []
  · subst m
    refine ⟨g.arc false 0 0 le_rfl (Nat.zero_le _),g.arc true 0 0 le_rfl (Nat.zero_le _), ?_, ?_⟩
    · simp [g.arc_cover_in]
    · rw [cover_cross, g.arc_cover_out, g.start]
      simp only [Ico_self,empty_union]
      rw [hP,List.append_nil, Set.inter_eq_left.mpr (g.positions_subset _)]
  have hpair := hp
  simp only [List.pairwise_append] at hpair
  obtain ⟨l,b,hl,hb,hlb,hr⟩ := fin_bounds hnil hpair.1.2.1
  let u := b.val + 1
  have hlu : l.val ≤ u := (show l.val ≤ b.val from hlb).trans (Nat.le_succ _)
  have hu : u ≤ N := Nat.succ_le_of_lt b.isLt
  have hlp (i : Fin N) (hi : i ∈ p) : i < l := hpair.1.2.2 _ hi _ hl
  have hbq (i : Fin N) (hi : i ∈ q) : b < i := hpair.2.2 _ (List.mem_append_right _ hb) _ hi
  have inside (i : Fin N) (hi : i ∈ m) : (g.cell i).carrier ⊆ Ico (g.time l) (g.time u) := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := hr i hi
    exact ⟨(g.time_mono h₁ i.isLt.le).trans hx.1,
      hx.2.trans_le (g.time_mono (Nat.succ_le_succ h₂) hu)⟩
  have before (i : Fin N) (hi : i ∈ p) : (g.cell i).carrier ⊆ Ico 0 (g.time l) := by
    intro x hx
    exact ⟨(g.time_bound i.isLt.le).1.trans hx.1,
      hx.2.trans_le (g.time_mono (Nat.succ_le_of_lt (hlp i hi)) l.isLt.le)⟩
  have after (i : Fin N) (hi : i ∈ q) : (g.cell i).carrier ⊆ Ico (g.time u) 7 := by
    intro x hx
    exact ⟨(g.time_mono (Nat.succ_le_of_lt (hbq i hi)) i.isLt.le).trans hx.1,
      hx.2.trans_le (g.time_bound (Nat.succ_le_of_lt i.isLt)).2⟩
  have hin : g.positions m ⊆ Ico (g.time l) (g.time u) := by
    rintro x ⟨i,hi,hx⟩; exact inside i hi hx
  have hout : g.positions (p++q) ⊆ Ico 0 (g.time l) ∪ Ico (g.time u) 7 := by
    rw [g.positions_append]
    exact union_subset_union (fun _ ⟨i,hi,hx⟩ => before i hi hx) (fun _ ⟨i,hi,hx⟩ => after i hi hx)
  have hd : Disjoint (Ico (g.time l) (g.time u)) (Ico 0 (g.time l) ∪ Ico (g.time u) 7) :=
    Set.disjoint_left.mpr fun _ hi h => h.elim
      (fun ho => (not_lt_of_ge hi.1) ho.2) (fun ho => (not_lt_of_ge ho.1) hi.2)
  have he : cover P.spans = g.positions m ∪ g.positions (p++q) := by
    rw [hP,g.positions_append,g.positions_append,g.positions_append]
    ext x
    simp only [mem_union]
    tauto
  refine ⟨g.arc false l u hlu hu, g.arc true l u hlu hu, ?_, ?_⟩
  · rw [cover_cross, g.arc_cover_in, he, Set.union_inter_distrib_right,
      Set.inter_eq_left.mpr hin, ((hd.symm).mono_left hout).inter_eq, union_empty]
  · rw [cover_cross, g.arc_cover_out, he, Set.union_inter_distrib_right,
      Set.inter_eq_left.mpr hout, (hd.mono_left hin).inter_eq, empty_union]

theorem binary_sectors {r N : ℕ} (g : TimeGrid N) {us vs ws : WellNestedMCFG.Tuple (Fin N)} {i : ℕ}
    (hreg : Regroup (insertTuple us vs i) ws)
    (hp : Placed ws) (P : Layout 7 r) (hP : cover P.spans = g.positions ws.flatten) :
    ∃ ai ao : CircularArc, cover (cross P.spans ai.spans) = g.positions vs.flatten ∧
      cover (cross P.spans ao.spans) = g.positions us.flatten := by
  have hflat : ws.flatten =
      (us.take i).flatten ++ vs.flatten ++ (us.drop i).flatten := by
    rw [hreg.flatten_eq,insertTuple]
    simp [List.flatten_append,List.append_assoc]
  obtain ⟨ai,ao,hi,ho⟩ := live_block_sectors g _ _ _ (hflat ▸ hp.2) P (hflat ▸ hP)
  refine ⟨ai,ao,hi,?_⟩
  have he : (us.take i).flatten ++ (us.drop i).flatten = us.flatten := by
    rw [← List.flatten_append,List.take_append_drop]
  exact he ▸ ho

end WellNestedWordProblem.MCFG.RankThree

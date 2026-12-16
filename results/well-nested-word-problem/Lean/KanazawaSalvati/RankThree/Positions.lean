import KanazawaSalvati.RankThree.Positioned
import KanazawaSalvati.RankThree.SpanLists
import Mathlib.Order.Interval.Set.Union
import Mathlib.Data.List.FinRange

/-!
Positioned tuples on a common time grid. The support of each positioned
component is one physical interval. In a binary rule the second operand
occupies one interval in the *live* order, even if the parent has holes.
-/

namespace WellNestedWordProblem.MCFG.RankThree

open Set List MeasureTheory BigOperators

structure TimeGrid (N : ℕ) where
  time : ℕ → ℝ
  strict : StrictMonoOn time (Icc 0 N)
  start : time 0 = 0
  finish : time N = 7

namespace TimeGrid

variable {N : ℕ} (g : TimeGrid N)

theorem time_mono {i j : ℕ} (h : i ≤ j) (hj : j ≤ N) :
    g.time i ≤ g.time j :=
  g.strict.monotoneOn ⟨Nat.zero_le _,h.trans hj⟩ ⟨Nat.zero_le _,hj⟩ h

theorem time_bound {i : ℕ} (hi : i ≤ N) : g.time i ∈ Icc (0 : ℝ) 7 := by
  exact ⟨g.start ▸ g.time_mono (Nat.zero_le i) hi, g.finish ▸ g.time_mono hi le_rfl⟩

def cell (i : Fin N) : Span := (g.time i, g.time (i.val+1))

theorem cell_valid (i : Fin N) : (g.cell i).Valid :=
  g.time_mono (Nat.le_succ _) (Nat.succ_le_of_lt i.isLt)

theorem cells_disjoint : DisjointSpans g.cell := by
  intro i j h
  rcases lt_or_gt_of_ne h with h | h
  · exact disjoint_of_order (g.time_mono (Nat.succ_le_of_lt h) j.isLt.le)
  · exact (disjoint_of_order (g.time_mono (Nat.succ_le_of_lt h) i.isLt.le)).symm

def positions (u : WellNestedMCFG.Word (Fin N)) : Set ℝ :=
  {t | ∃ i ∈ u, t ∈ (g.cell i).carrier}

@[simp] theorem mem_positions (u : WellNestedMCFG.Word (Fin N)) (t : ℝ) :
    t ∈ g.positions u ↔ ∃ i ∈ u, t ∈ (g.cell i).carrier := Iff.rfl

@[simp] theorem positions_nil : g.positions [] = ∅ := by ext; simp

@[simp] theorem positions_append (u v : WellNestedMCFG.Word (Fin N)) :
    g.positions (u ++ v) = g.positions u ∪ g.positions v := by
  ext t
  simp only [mem_positions, List.mem_append, Set.mem_union]
  constructor
  · rintro ⟨i,hi | hi,ht⟩
    · exact Or.inl ⟨i,hi,ht⟩
    · exact Or.inr ⟨i,hi,ht⟩
  · rintro (⟨i,hi,ht⟩ | ⟨i,hi,ht⟩)
    · exact ⟨i,Or.inl hi,ht⟩
    · exact ⟨i,Or.inr hi,ht⟩

theorem positions_mono {u v : WellNestedMCFG.Word (Fin N)} (h : u ⊆ v) : g.positions u ⊆ g.positions v := by
  rintro t ⟨i,hi,ht⟩
  exact ⟨i,h hi,ht⟩

theorem positions_disjoint {u v : WellNestedMCFG.Word (Fin N)} (h : ∀ i ∈ u, i ∉ v) :
    Disjoint (g.positions u) (g.positions v) := by
  refine Set.disjoint_left.mpr ?_
  rintro t ⟨i,hi,hti⟩ ⟨j,hj,htj⟩
  by_cases he : i = j
  · exact h i hi (he ▸ hj)
  · exact Set.disjoint_left.mp (g.cells_disjoint he) hti htj

theorem positions_of_window (u : WellNestedMCFG.Word (Fin N)) (l : ℕ) (hl : l+u.length ≤ N)
    (hu : ∀ i : Fin N, i ∈ u ↔ l ≤ i.val ∧ i.val < l+u.length) :
    g.positions u = Ico (g.time l) (g.time (l+u.length)) := by
  ext t
  constructor
  · rintro ⟨i,hi,ht⟩
    have hh := (hu i).mp hi
    exact ⟨(g.time_mono hh.1 i.isLt.le).trans ht.1,
      ht.2.trans_le (g.time_mono (Nat.succ_le_of_lt hh.2) hl)⟩
  · intro ht
    have hb := Ico_subset_biUnion_Ico u.length (fun j => g.time (l+j))
    have ht' := hb (by simpa using ht)
    simp only [Set.mem_iUnion, Finset.mem_range] at ht'
    obtain ⟨j,hj,hj'⟩ := ht'
    have hlt : l+j < N := by omega
    exact ⟨⟨l+j,hlt⟩, (hu _).mpr ⟨by simp, by dsimp; omega⟩,
      by simpa [cell, Span.carrier, Nat.add_assoc] using hj'⟩

end TimeGrid

theorem infix_positions {N : ℕ} {u : WellNestedMCFG.Word (Fin N)} (h : u <:+: List.finRange N) :
    ∃ l : ℕ, l+u.length ≤ N ∧ ∀ i : Fin N, i ∈ u ↔ l ≤ i.val ∧ i.val < l+u.length := by
  obtain ⟨p,q,he⟩ := h
  have hl : p.length+u.length+q.length = N := by
    simpa [List.length_finRange, Nat.add_assoc] using congrArg List.length he
  have hg (j : ℕ) (hj : j < u.length) : (u[j]'hj).val = p.length+j := by
    have hlt : p.length+j < N := by omega
    have he' := congrArg (fun v : List (Fin N) => v[p.length+j]?) he
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega),
      Nat.add_sub_cancel_left, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (by simpa)] at he'
    simpa using congrArg Fin.val (Option.some.inj he')
  refine ⟨p.length, by omega, fun i => ?_⟩
  constructor
  · intro hi
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hi
    rw [hg j hj]
    omega
  · rintro ⟨ha,hb⟩
    have hlt : i.val-p.length < u.length := by omega
    have heq : u[i.val-p.length]'hlt = i := by
      apply Fin.ext
      rw [hg _ hlt]
      omega
    exact heq ▸ List.getElem_mem hlt

def Placed {N : ℕ} (ws : WellNestedMCFG.Tuple (Fin N)) : Prop :=
  (∀ u ∈ ws, u <:+: List.finRange N) ∧ ws.flatten.Pairwise (· < ·)

theorem placed_full {N : ℕ} {ws : WellNestedMCFG.Tuple (Fin N)} (h : ws.flatten = List.finRange N) :
    Placed ws := by
  refine ⟨fun u hu => ?_, ?_⟩
  · rw [← h]
    exact List.infix_of_mem_flatten hu
  · rw [h]
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    simpa using hij

theorem Placed.letter {N : ℕ} {sides : Sides (Fin N)} {ws : WellNestedMCFG.Tuple (Fin N)}
    (ht : sides.length = ws.length) (h : Placed (surround sides ws)) : Placed ws :=
  ⟨fun u hu => by
    obtain ⟨z,hz,huz⟩ := child_infix_of_surround ht hu
    exact huz.trans (h.1 z hz),
    h.2.sublist (flatten_surround_sublist ht)⟩

theorem Placed.regroup {N : ℕ} {ws us : WellNestedMCFG.Tuple (Fin N)}
    (hr : Regroup us ws) (h : Placed ws) : Placed us :=
  ⟨fun u hu => by
    obtain ⟨z,hz,huz⟩ := input_infix_of_regroup hr hu
    exact huz.trans (h.1 z hz),
    hr.flatten_eq ▸ h.2⟩

theorem Placed.insert_children {N : ℕ} {us vs : WellNestedMCFG.Tuple (Fin N)} {i : ℕ}
    (h : Placed (insertTuple us vs i)) : Placed us ∧ Placed vs := by
  have hup : (us.take i ++ us.drop i).Sublist (insertTuple us vs i) := by
    simpa [insertTuple, List.append_assoc] using
      (List.Sublist.refl (us.take i)).append (List.sublist_append_right vs (us.drop i))
  rw [List.take_append_drop] at hup
  have hvp : vs.Sublist (insertTuple us vs i) := by
    exact (List.sublist_append_right (us.take i) vs).trans
      (List.sublist_append_left (us.take i ++ vs) (us.drop i))
  exact ⟨⟨fun u hu => h.1 u (hup.subset hu),h.2.sublist hup.flatten⟩,
    ⟨fun u hu => h.1 u (hvp.subset hu),h.2.sublist hvp.flatten⟩⟩

private theorem pairwise_of_flatten {N : ℕ} {zs : WellNestedMCFG.Tuple (Fin N)}
    (hh : zs.flatten.Pairwise (· < ·)) :
    zs.Pairwise (fun u v => ∀ x ∈ u, ∀ y ∈ v, x < y) := by
  induction zs with
  | nil => exact .nil
  | cons z zs ih =>
    rw [List.flatten_cons, List.pairwise_append] at hh
    refine .cons ?_ (ih hh.2.1)
    intro v hv x hx y hy
    exact hh.2.2 x hx y (List.mem_flatten.mpr ⟨v,hv,hy⟩)

theorem placed_layout {N r : ℕ} (g : TimeGrid N) {ws : WellNestedMCFG.Tuple (Fin N)}
    (hlen : ws.length ≤ r) (h : Placed ws) :
    ∃ p : Layout 7 r, cover p.spans = g.positions ws.flatten ∧
      ∀ i, ∃ a b : ℕ, a ≤ b ∧ b ≤ N ∧ p.spans i = (g.time a,g.time b) := by
  classical
  let zs := ws.filter (fun z => !z.isEmpty)
  have hzlen : zs.length ≤ ws.length := List.length_filter_le _ _
  have hzne (z : WellNestedMCFG.Word (Fin N)) (hz : z ∈ zs) : z ≠ [] := by
    have hh := (List.mem_filter.mp hz).2
    by_contra he
    simp [he] at hh
  have hwin (z : WellNestedMCFG.Word (Fin N)) (hz : z ∈ zs) := infix_positions (h.1 z (List.mem_filter.mp hz).1)
  let startOf (z : WellNestedMCFG.Word (Fin N)) : ℕ :=
    if hz : z ∈ zs then Classical.choose (hwin z hz) else 0
  have hwin' (z : WellNestedMCFG.Word (Fin N)) (hz : z ∈ zs) :
      startOf z + z.length ≤ N ∧
        ∀ i : Fin N, i ∈ z ↔ startOf z ≤ i.val ∧ i.val < startOf z + z.length := by
    simpa only [startOf, dite_eq_left hz] using Classical.choose_spec (hwin z hz)
  let spanOf (z : WellNestedMCFG.Word (Fin N)) : Span := (g.time (startOf z), g.time (startOf z+z.length))
  let ps := zs.map spanOf
  have hv (p : Span) (hp : p ∈ ps) : p.Valid := by
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hp
    exact g.time_mono (Nat.le_add_right _ _) (hwin' z hz).1
  have hb (p : Span) (hp : p ∈ ps) : 0 ≤ p.1 ∧ p.2 ≤ 7 := by
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hp
    have htt := (hwin' z hz).1
    exact ⟨(g.time_bound (by omega : startOf z ≤ N)).1, (g.time_bound htt).2⟩
  have hpw := pairwise_of_flatten (h.2.sublist (List.filter_sublist.flatten :
    zs.flatten.Sublist ws.flatten))
  have ho : Ordered ps := by
    unfold Ordered
    rw [List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ hpw
    intro u v hu hv huv
    obtain ⟨hu', huc⟩ := hwin' u hu
    obtain ⟨hv', hvc⟩ := hwin' v hv
    have hupos := List.length_pos_iff.mpr (hzne u hu)
    have hvpos := List.length_pos_iff.mpr (hzne v hv)
    let x : Fin N := ⟨startOf u + u.length - 1,by omega⟩
    let y : Fin N := ⟨startOf v,by omega⟩
    have hx : x ∈ u := (huc x).mpr (by dsimp [x]; omega)
    have hy : y ∈ v := (hvc y).mpr (by dsimp [y]; omega)
    have hp : x.val < y.val := huv x hx y hy
    exact g.time_mono (by dsimp [x,y] at hp; omega) (by omega)
  obtain ⟨p,hp,hends⟩ := exists_layout (T := 7) (r := r) (by norm_num) ps
    (by simpa [ps] using hzlen.trans hlen) hv hb ho
  refine ⟨p, ?_, ?_⟩
  · rw [hp]
    ext t
    constructor
    · intro ht
      obtain ⟨s,hs,hst⟩ := mem_listCover.mp ht
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hs
      have hcv := g.positions_of_window z (startOf z) (hwin' z hz).1 (hwin' z hz).2
      change t ∈ Ico _ _ at hst
      rw [← hcv] at hst
      obtain ⟨i,hi,hit⟩ := (g.mem_positions z t).mp hst
      exact ⟨i,List.mem_flatten.mpr ⟨z,(List.mem_filter.mp hz).1,hi⟩,hit⟩
    · rintro ⟨i,hi,hit⟩
      obtain ⟨z,hz,hiz⟩ := List.mem_flatten.mp hi
      have hzm : z ∈ zs := List.mem_filter.mpr ⟨hz,by cases z <;> simp_all⟩
      have ht : t ∈ g.positions z := ⟨i,hiz,hit⟩
      rw [g.positions_of_window z (startOf z) (hwin' z hzm).1 (hwin' z hzm).2] at ht
      exact mem_listCover.mpr ⟨spanOf z,List.mem_map_of_mem hzm,ht⟩
  · intro i
    rcases hends i with hi | hi
    · obtain ⟨z,hz,he⟩ := List.mem_map.mp hi
      exact ⟨startOf z, startOf z+z.length, Nat.le_add_right _ _, (hwin' z hz).1, he.symm⟩
    · exact ⟨N,N,le_rfl,le_rfl,by rw [hi,g.finish]⟩

end WellNestedWordProblem.MCFG.RankThree

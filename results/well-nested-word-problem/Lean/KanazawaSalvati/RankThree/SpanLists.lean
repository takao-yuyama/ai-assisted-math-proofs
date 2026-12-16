import KanazawaSalvati.RankThree.Layouts

/-!
List presentations of the same supports. Adjacent nonempty intervals can
be coalesced. Presentations with strictly separated nonempty intervals are
used when following the endpoints of a decreasing chain.
-/

namespace WellNestedWordProblem.MCFG.RankThree

open Set MeasureTheory BigOperators

abbrev getSpans (xs : List Span) : Fin xs.length → Span := xs.get

def listCover (xs : List Span) : Set ℝ := cover (getSpans xs)

theorem mem_listCover {xs : List Span} {x : ℝ} :
    x ∈ listCover xs ↔ ∃ p ∈ xs, x ∈ p.carrier := by
  simp only [listCover, mem_cover]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨xs.get i, List.get_mem _ _, hi⟩
  · rintro ⟨p,hp,hi⟩
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hp
    exact ⟨i,hi⟩

@[simp] theorem listCover_nil : listCover [] = ∅ := by
  ext x; simp [mem_listCover]

@[simp] theorem listCover_cons (p : Span) (xs : List Span) :
    listCover (p::xs) = p.carrier ∪ listCover xs := by
  ext x
  simp only [mem_listCover, mem_union, List.mem_cons]
  constructor
  · rintro ⟨q,rfl | h,hq⟩
    · exact Or.inl hq
    · exact Or.inr ⟨q,h,hq⟩
  · rintro (h | ⟨q,h,hq⟩)
    · exact ⟨p,Or.inl rfl,h⟩
    · exact ⟨q,Or.inr h,hq⟩

@[simp] theorem listCover_append (xs ys : List Span) :
    listCover (xs ++ ys) = listCover xs ∪ listCover ys := by
  induction xs with
  | nil => simp
  | cons p xs ih => simp [ih, union_assoc]

theorem listCover_bound {xs : List Span} {a b : ℝ}
    (hb : ∀ p ∈ xs, a ≤ p.1 ∧ p.2 ≤ b) : listCover xs ⊆ Ico a b := by
  intro x hx
  obtain ⟨p,hp,hx⟩ := mem_listCover.mp hx
  exact ⟨(hb p hp).1.trans hx.1, hx.2.trans_le (hb p hp).2⟩

theorem subset_span_bound {p q : Span} (hp : p.1 < p.2) (h : p.carrier ⊆ q.carrier) :
    q.1 ≤ p.1 ∧ p.2 ≤ q.2 := by
  have hq := h (show p.1 ∈ p.carrier from ⟨le_rfl,hp⟩)
  refine ⟨hq.1, le_of_not_gt fun ht => ?_⟩
  have hh : q.2 ∈ p.carrier := ⟨hq.2.le, ht⟩
  exact (lt_irrefl _) (h hh).2

def Ordered (xs : List Span) : Prop := xs.Pairwise (fun p q => p.2 ≤ q.1)

def Separated (xs : List Span) : Prop := xs.Pairwise (fun p q => p.2 < q.1)

theorem ordered_get {xs : List Span} (h : Ordered xs) {i j : Fin xs.length} (hij : i < j) :
    (xs.get i).2 ≤ (xs.get j).1 := List.pairwise_iff_get.mp h i j hij

theorem separated_get {xs : List Span} (h : Separated xs) {i j : Fin xs.length} (hij : i < j) :
    (xs.get i).2 < (xs.get j).1 := List.pairwise_iff_get.mp h i j hij

theorem Separated.ordered {xs : List Span} (h : Separated xs) : Ordered xs :=
  h.imp (fun hpq => hpq.le)

theorem disjoint_get {xs : List Span} (h : Ordered xs) : DisjointSpans (getSpans xs) := by
  intro i j hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact disjoint_of_order (ordered_get h hij)
  · exact (disjoint_of_order (ordered_get h hji)).symm

theorem exists_layout {T : ℝ} {r : ℕ} (hT : 0 ≤ T) (xs : List Span)
    (hl : xs.length ≤ r) (hv : ∀ p ∈ xs, p.Valid)
    (hb : ∀ p ∈ xs, 0 ≤ p.1 ∧ p.2 ≤ T) (ho : Ordered xs) :
    ∃ p : Layout T r, cover p.spans = listCover xs ∧
      ∀ i, p.spans i ∈ xs ∨ p.spans i = (T,T) := by
  let extra : List Span := List.replicate (r-xs.length) (T,T)
  let ys := xs ++ extra
  have hlen : ys.length = r := by simp [ys, extra, Nat.add_sub_of_le hl]
  have hextra : ∀ p ∈ extra, p = (T,T) := fun _ => List.eq_of_mem_replicate
  have hv' : ∀ p ∈ ys, p.Valid := by
    intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact hv _ h
    · rw [hextra _ h]
      exact le_rfl
  have hb' : ∀ p ∈ ys, 0 ≤ p.1 ∧ p.2 ≤ T := by
    intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact hb _ h
    · rw [hextra _ h]
      exact ⟨hT,le_rfl⟩
  have ho' : Ordered ys := by
    rw [Ordered, List.pairwise_append]
    refine ⟨ho, ?_, ?_⟩
    · have hrep (n : ℕ) : (List.replicate n ((T,T) : Span)).Pairwise (fun p q => p.2 ≤ q.1) := by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [List.replicate_succ, List.pairwise_cons]
          exact ⟨fun x hx => by rw [List.eq_of_mem_replicate hx], ih⟩
      exact hrep _
    · intro p hp q hq
      rw [hextra _ hq]
      exact (hb _ hp).2
  let ix (i : Fin r) : Fin ys.length := i.cast hlen.symm
  let I := fun i : Fin r => ys.get (ix i)
  have hi : ∀ i, I i ∈ ys := fun i => List.get_mem _ _
  refine ⟨Layout.ofSpans I (fun i => (hb' _ (hi i)).1) (fun i => (hb' _ (hi i)).2)
    (fun i => hv' _ (hi i)) (fun i j h => ordered_get ho' (show ix i < ix j from h)), ?_, ?_⟩
  · rw [Layout.spans_ofSpans]
    have he : cover I = listCover ys := by
      ext x
      constructor
      · rintro hx
        obtain ⟨i,hi'⟩ := (mem_cover I x).mp hx
        exact mem_listCover.mpr ⟨I i,hi i,hi'⟩
      · intro hx
        obtain ⟨i,hi⟩ := (mem_cover (getSpans ys) x).mp hx
        exact (mem_cover I x).mpr ⟨i.cast hlen,hi⟩
    rw [he, listCover_append]
    have hempty : listCover extra = ∅ := by
      ext x
      simp only [mem_listCover, mem_empty_iff_false, iff_false]
      rintro ⟨p,hp,hx⟩
      rw [hextra p hp] at hx
      exact (not_lt_of_ge hx.1) hx.2
    simp [hempty]
  · intro i
    rw [Layout.spans_ofSpans]
    exact (List.mem_append.mp (hi i)).imp id (hextra _)

theorem list_of_layout {T : ℝ} {r : ℕ} (p : Layout T r) :
    ∃ xs : List Span, xs.length = r ∧ (∀ q ∈ xs, q.Valid) ∧
      (∀ q ∈ xs, 0 ≤ q.1 ∧ q.2 ≤ T) ∧ Ordered xs ∧ listCover xs = cover p.spans := by
  let xs := List.ofFn p.spans
  refine ⟨xs, List.length_ofFn, ?_, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
    exact p.valid_span i
  · intro q hq
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
    exact ⟨p.lower i,p.upper i⟩
  · apply List.pairwise_iff_get.mpr
    intro i j hij
    simp only [xs, List.get_eq_getElem, List.getElem_ofFn]
    exact p.order hij
  · ext x
    simp [mem_listCover, xs, List.mem_ofFn]

theorem normalize_spans (xs : List Span) (hv : ∀ p ∈ xs, p.Valid) (ho : Ordered xs) :
    ∃ ys, ys.length ≤ xs.length ∧ (∀ p ∈ ys, p.1 < p.2) ∧
      Separated ys ∧ listCover ys = listCover xs := by
  induction xs with
  | nil => exact ⟨[],le_rfl,by simp,List.Pairwise.nil,rfl⟩
  | cons p xs ih =>
    obtain ⟨hp,hs⟩ := List.pairwise_cons.mp ho
    obtain ⟨ys,hlen,hy,hysep,hycov⟩ := ih (fun q hq => hv q (by simp [hq])) hs
    have hpv := hv p List.mem_cons_self
    by_cases hel : p.1 = p.2
    · refine ⟨ys, by simpa using hlen.trans (Nat.le_succ _), hy, hysep, ?_⟩
      simpa [listCover_cons, Span.carrier, hel] using hycov
    have hpos : p.1 < p.2 := lt_of_le_of_ne hpv hel
    have hpy : ∀ q ∈ ys, p.2 ≤ q.1 := by
      intro q hq
      have hx : q.1 ∈ listCover ys := mem_listCover.mpr ⟨q,hq,le_rfl,hy q hq⟩
      rw [hycov] at hx
      obtain ⟨z,hz,hx⟩ := mem_listCover.mp hx
      exact (hp z hz).trans hx.1
    cases ys with
    | nil =>
      refine ⟨[p],by simp,by simpa using hpos,by simp [Separated],?_⟩
      simp [← hycov]
    | cons q ys =>
      have hpq := hpy q List.mem_cons_self
      have hqpos := hy q List.mem_cons_self
      obtain ⟨hq,ht⟩ := List.pairwise_cons.mp hysep
      by_cases he : p.2 = q.1
      · let pq : Span := (p.1,q.2)
        have hpqpos : pq.1 < pq.2 := hpos.trans (hpq.trans_lt hqpos)
        refine ⟨pq::ys,by simpa using hlen.trans (Nat.le_succ _), ?_, List.Pairwise.cons hq ht, ?_⟩
        · intro z hz
          exact (List.mem_cons.mp hz).elim (fun e => e ▸ hpqpos)
            (fun hh => hy z (List.mem_cons_of_mem _ hh))
        · simp only [listCover_cons] at hycov ⊢
          rw [← hycov, ← union_assoc]
          congr 1
          change Ico p.1 q.2 = Ico p.1 p.2 ∪ Ico q.1 q.2
          have hh : p.2 ≤ q.2 := by rw [he]; exact hqpos.le
          rw [← he, Ico_union_Ico_eq_Ico hpv hh]
      · have hlt : p.2 < q.1 := lt_of_le_of_ne hpq he
        refine ⟨p::q::ys, by simpa using Nat.succ_le_succ hlen, ?_, ?_, by simp [hycov]⟩
        · intro z hz
          exact (List.mem_cons.mp hz).elim (fun e => e ▸ hpos) (hy z)
        · apply List.Pairwise.cons _ hysep
          intro z hz
          exact (List.mem_cons.mp hz).elim (fun e => e ▸ hlt)
            (fun h => hlt.trans (hqpos.trans (hq z h)))

end WellNestedWordProblem.MCFG.RankThree

import KanazawaSalvati.RankThree.InitialChain
import KanazawaSalvati.RankThree.SpanLists

/-!
An interval of continuous endpoint motion inside a mass-parametrized
decreasing chain. Use a time of maximal component count and move a short
distance to its right. Every old component survives there, so the fixed
bound on the count prevents new splits.
-/

namespace WellNestedWordProblem.MCFG.RankThree

open Set MeasureTheory BigOperators
open scoped Topology

theorem span_contained_in_one {k : ℕ} (P : Fin k → Span)
    (hs : ∀ i j, i < j → (P i).2 < (P j).1) {p : Span} (hp : p.1 < p.2)
    (hsub : p.carrier ⊆ cover P) :
    ∃ i, (P i).1 ≤ p.1 ∧ p.2 ≤ (P i).2 := by
  obtain ⟨i,hi⟩ := (mem_cover P p.1).mp (hsub ⟨le_rfl,hp⟩)
  refine ⟨i,hi.1,le_of_not_gt fun h => ?_⟩
  have hm : (P i).2 ∈ p.carrier := ⟨hi.2.le,h⟩
  obtain ⟨j,hj⟩ := (mem_cover P _).mp (hsub hm)
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact (not_le_of_gt (hs i j hlt)) hj.1
  · exact (lt_irrefl _) hj.2
  · exact (not_lt_of_ge ((hs j i hgt).le.trans (hi.1.trans hi.2.le))) hj.2

theorem matching_spans {k l : ℕ} (P : Fin k → Span) (Q : Fin l → Span)
    (hp : ∀ i, (P i).1 < (P i).2) (hq : ∀ i, (Q i).1 < (Q i).2)
    (hsp : ∀ i j, i < j → (P i).2 < (P j).1)
    (hsq : ∀ i j, i < j → (Q i).2 < (Q j).1)
    (hsub : cover Q ⊆ cover P) (hl : l ≤ k)
    (hsmall : ∀ i, mass P - mass Q < (P i).length) :
    ∃ R : Fin k → Span, cover R = cover Q ∧
      (∀ i, (R i).1 < (R i).2) ∧
      ∀ i, (P i).1 ≤ (R i).1 ∧ (R i).2 ≤ (P i).2 := by
  classical
  have hdP : DisjointSpans P := by
    intro i j h
    rcases lt_or_gt_of_ne h with hh | hh
    · exact disjoint_of_order (hsp i j hh).le
    · exact (disjoint_of_order (hsp j i hh).le).symm
  have hdQ : DisjointSpans Q := by
    intro i j h
    rcases lt_or_gt_of_ne h with hh | hh
    · exact disjoint_of_order (hsq i j hh).le
    · exact (disjoint_of_order (hsq j i hh).le).symm
  choose a ha using fun j : Fin l =>
    span_contained_in_one P hsp (hq j) (fun x hx => hsub ((mem_cover Q x).mpr ⟨j,hx⟩))
  have hsurj : Function.Surjective a := by
    intro i
    by_contra! h
    let E : Unit → Span := fun _ => P i
    have hEd : DisjointSpans E := fun j k hj => False.elim (hj (Subsingleton.elim j k))
    have hEc : cover E = (P i).carrier := by ext x; simp [E]
    have hQd : Disjoint (cover Q) (cover E) := by
      rw [hEc]
      refine Set.disjoint_left.mpr ?_
      intro x hx he
      obtain ⟨j,hj⟩ := (mem_cover Q x).mp hx
      apply Set.disjoint_left.mp (hdP (h j)) _ he
      exact ⟨(ha j).1.trans hj.1,hj.2.trans_le (ha j).2⟩
    have hsub' : cover (Sum.elim Q E) ⊆ cover P := by
      rw [cover_sum, hEc]
      exact union_subset hsub (fun x hx => (mem_cover P x).mpr ⟨i,hx⟩)
    have hle := mass_mono (I := Sum.elim Q E) (J := P)
      (fun v => Sum.rec (fun j => (hq j).le) (fun _ => (hp i).le) v)
      (fun j => (hp j).le) (disjointSpans_sum hdQ hEd hQd) hdP hsub'
    have heq : mass (Sum.elim Q E) = mass Q + (P i).length := by
      simp [mass, Fintype.sum_sum_type, E]
    rw [heq] at hle
    linarith [hsmall i]
  have hcard : k ≤ l := by simpa using Fintype.card_le_of_surjective a hsurj
  have hh : Fintype.card (Fin l) = Fintype.card (Fin k) := by simp [Nat.le_antisymm hl hcard]
  have hbij : Function.Bijective a :=
    (Fintype.bijective_iff_surjective_and_card a).mpr ⟨hsurj,hh⟩
  let e := (Equiv.ofBijective a hbij).symm
  let R := Q ∘ e
  refine ⟨R, ?_, fun i => hq (e i), ?_⟩
  · ext x
    simp only [mem_cover,R,Function.comp_apply]
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨e i,hi⟩
    · rintro ⟨j,hj⟩
      exact ⟨e.symm j, by simpa using hj⟩
  · intro i
    have he : a (e i) = i := (Equiv.ofBijective a hbij).apply_symm_apply i
    simpa only [R, Function.comp_apply, he] using ha (e i)

structure StableEnds (γ : PlanePath) (k : ℕ) (a b : ℝ) where
  spans : Icc a b → Fin k → Span
  valid : ∀ t i, (spans t i).1 < (spans t i).2
  separate : ∀ t i j, i < j → (spans t i).2 < (spans t j).1
  bounds : ∀ t i, 0 ≤ (spans t i).1 ∧ (spans t i).2 ≤ 7
  mass_eq : ∀ t, mass (spans t) = 7 - t.val
  balance : ∀ t, displacement γ (spans t) = 0
  ends_mono : ∀ i, Monotone (fun t => (spans t i).1)
  ends_anti : ∀ i, Antitone (fun t => (spans t i).2)

namespace StableEnds

variable {γ : PlanePath} {k : ℕ} {a b : ℝ} (W : StableEnds γ k a b)

theorem length_drop {s t : Icc a b} (hst : s ≤ t) (i : Fin k) :
    (W.spans s i).length - (W.spans t i).length ≤ t.val - s.val := by
  have h : (∑ j, ((W.spans s j).length - (W.spans t j).length)) = t.val-s.val := by
    rw [Finset.sum_sub_distrib, ← mass, ← mass, W.mass_eq, W.mass_eq]
    ring
  rw [← h]
  apply Finset.single_le_sum _ (Finset.mem_univ i)
  intro j _
  unfold Span.length
  linarith [W.ends_mono j hst, W.ends_anti j hst]

theorem continuous_lo (i : Fin k) : Continuous (fun t => (W.spans t i).1) := by
  apply (LipschitzWith.of_dist_le_mul (K := 1) ?_).continuous
  intro s t
  rcases le_total s t with h | h
  · have hd := W.length_drop h i
    simp only [Subtype.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    rw [abs_of_nonpos (sub_nonpos.mpr (W.ends_mono i h)),
      abs_of_nonpos (sub_nonpos.mpr (show s.val ≤ t.val from h))]
    unfold Span.length at hd
    linarith [W.ends_anti i h]
  · have hd := W.length_drop h i
    simp only [Subtype.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    rw [abs_of_nonneg (sub_nonneg.mpr (W.ends_mono i h)),
      abs_of_nonneg (sub_nonneg.mpr (show t.val ≤ s.val from h))]
    unfold Span.length at hd
    linarith [W.ends_anti i h]

theorem continuous_hi (i : Fin k) : Continuous (fun t => (W.spans t i).2) := by
  apply (LipschitzWith.of_dist_le_mul (K := 1) ?_).continuous
  intro s t
  rcases le_total s t with h | h
  · have hd := W.length_drop h i
    simp only [Subtype.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    rw [abs_of_nonneg (sub_nonneg.mpr (W.ends_anti i h)),
      abs_of_nonpos (sub_nonpos.mpr (show s.val ≤ t.val from h))]
    unfold Span.length at hd
    linarith [W.ends_mono i h]
  · have hd := W.length_drop h i
    simp only [Subtype.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
    rw [abs_of_nonpos (sub_nonpos.mpr (W.ends_anti i h)),
      abs_of_nonneg (sub_nonneg.mpr (show t.val ≤ s.val from h))]
    unfold Span.length at hd
    linarith [W.ends_mono i h]

end StableEnds

theorem exists_stable_ends {r : ℕ} {γ : PlanePath} {δ : ℝ} (hδ : 0 < δ)
    (S : Icc (0 : ℝ) δ → Layout 7 r)
    (hm : ∀ t, mass (S t).spans = 7 - t.val)
    (hbal : ∀ t, displacement γ (S t).spans = 0)
    (hS : ∀ ⦃t u⦄, t ≤ u → cover (S u).spans ⊆ cover (S t).spans) :
    ∃ k ≤ r, ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b < δ ∧ Nonempty (StableEnds γ k a b) := by
  classical
  have hnorm (t : Icc (0 : ℝ) δ) :
      ∃ xs : List Span, xs.length ≤ r ∧ (∀ p ∈ xs, p.1 < p.2) ∧
        Separated xs ∧ listCover xs = cover (S t).spans := by
    obtain ⟨ws,hlen,hv,_,ho,he⟩ := list_of_layout (S t)
    obtain ⟨xs,hlen',hx,hsp,hc⟩ := normalize_spans ws hv ho
    exact ⟨xs,hlen'.trans_eq hlen,hx,hsp,hc.trans he⟩
  choose L hlen hpos hsep hcover using hnorm
  let admissible (k : ℕ) := ∃ t : Icc (0 : ℝ) δ, t.val < δ ∧ (L t).length = k
  have hex : ∃ k ≤ r, admissible k :=
    ⟨(L ⟨0,le_rfl,hδ.le⟩).length,hlen _,⟨0,le_rfl,hδ.le⟩,hδ,rfl⟩
  let k := Nat.findGreatest admissible r
  have hk : k ≤ r := Nat.findGreatest_le r
  obtain ⟨k₀,hk₀,hk₀'⟩ := hex
  obtain ⟨t₀,ht₀,hklen⟩ := Nat.findGreatest_spec hk₀ hk₀'
  have hmax (t : Icc (0 : ℝ) δ) (ht : t.val < δ) : (L t).length ≤ k :=
    Nat.le_findGreatest (hlen t) ⟨t,ht,rfl⟩
  let counts := insert (δ - t₀.val) ((L t₀).map Span.length).toFinset
  have hn : counts.Nonempty := ⟨δ-t₀.val,Finset.mem_insert_self _ _⟩
  let d := counts.min' hn
  have hd : 0 < d := by
    dsimp [d]
    have hh := Finset.min'_mem counts hn
    rcases Finset.mem_insert.mp hh with he | he
    · rw [he]; linarith
    · obtain ⟨p,hp,he⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
      rw [← he]
      exact sub_pos.mpr (hpos t₀ p hp)
  have hdt : d ≤ δ - t₀.val := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  let a := t₀.val
  let b := a + d / 2
  have hab : a < b := by dsimp [b]; linarith
  have hb : b < δ := by dsimp [b,a]; linarith
  let restrict (t : Icc a b) : Icc (0 : ℝ) δ :=
    ⟨t.val, t₀.prop.1.trans t.prop.1, t.prop.2.trans hb.le⟩
  let P := getSpans (L t₀)
  have lp (t : Icc (0 : ℝ) δ) (i : Fin (L t).length) :
      (getSpans (L t) i).1 < (getSpans (L t) i).2 :=
    hpos _ _ (List.get_mem _ _)
  have mass_list (t : Icc (0 : ℝ) δ) : mass (getSpans (L t)) = 7-t.val :=
    (displacement_ext id (fun i => (lp t i).le) (S t).valid_span
      (disjoint_get (hsep t).ordered) (S t).disjoint (hcover t)).trans (hm t)
  have hmatch (t : Icc a b) : ∃ R : Fin (L t₀).length → Span,
      cover R = cover (S (restrict t)).spans ∧ (∀ i, (R i).1 < (R i).2) ∧
        ∀ i, (P i).1 ≤ (R i).1 ∧ (R i).2 ≤ (P i).2 := by
    let u := restrict t
    have hsmall (i : Fin (L t₀).length) :
        mass P - mass (getSpans (L u)) < (P i).length := by
      have hd' : d ≤ (P i).length := Finset.min'_le _ _ (Finset.mem_insert_of_mem
        (List.mem_toFinset.mpr (List.mem_map_of_mem (List.get_mem (L t₀) i))))
      dsimp [P] at *
      rw [mass_list,mass_list]
      have ht := t.prop.2
      change t.val ≤ a + d/2 at ht
      change _ < _
      dsimp [u,restrict,a] at *
      linarith
    have hu : u.val < δ := t.prop.2.trans_lt hb
    obtain ⟨R,hr,hposR,hsubR⟩ := matching_spans P (getSpans (L u)) (lp t₀) (lp u)
      (fun _ _ h => separated_get (hsep t₀) h) (fun _ _ h => separated_get (hsep u) h)
      (by change listCover (L u) ⊆ listCover (L t₀); rw [hcover,hcover]; exact hS t.prop.1)
      ((hmax u hu).trans_eq hklen.symm) hsmall
    exact ⟨R,hr.trans (hcover u),hposR,hsubR⟩
  choose R hc hv hr using hmatch
  have hsepR (t : Icc a b) (i j : Fin (L t₀).length) (h : i < j) :
      (R t i).2 < (R t j).1 :=
    (hr t i).2.trans_lt ((separated_get (hsep t₀) h).trans_le (hr t j).1)
  have hdR (t : Icc a b) : DisjointSpans (R t) := by
    intro i j hn
    rcases lt_or_gt_of_ne hn with h | h
    · exact disjoint_of_order (hsepR t i j h).le
    · exact (disjoint_of_order (hsepR t j i h).le).symm
  have hnest {s t : Icc a b} (hst : s ≤ t) (i : Fin (L t₀).length) :
      (R s i).1 ≤ (R t i).1 ∧ (R t i).2 ≤ (R s i).2 := by
    have hsub : cover (R t) ⊆ cover (R s) := by rw [hc,hc]; exact hS hst
    obtain ⟨j,hj⟩ := span_contained_in_one (R s) (hsepR s) (hv t i)
      (fun x hx => hsub ((mem_cover _ _).mpr ⟨i,hx⟩))
    have hji : j = i := by
      by_contra hne
      have hx : (R t i).1 ∈ (P i).carrier :=
        ⟨(hr t i).1,(hv t i).trans_le (hr t i).2⟩
      have hy : (R t i).1 ∈ (P j).carrier :=
        ⟨(hr s j).1.trans hj.1,(hv t i).trans_le (hj.2.trans (hr s j).2)⟩
      exact Set.disjoint_left.mp (disjoint_get (hsep t₀).ordered hne) hy hx
    simpa [hji] using hj
  refine ⟨(L t₀).length,hlen _,a,b,t₀.prop.1,hab,hb,⟨{
    spans := R
    valid := hv
    separate := hsepR
    bounds := ?_
    mass_eq := ?_
    balance := ?_
    ends_mono := fun i _ _ h => (hnest h i).1
    ends_anti := fun i _ _ h => (hnest h i).2
  }⟩⟩
  · intro t i
    exact subset_span_bound (q := (0,7)) (hv t i) (fun x hx =>
      (S (restrict t)).cover_subset (hc t ▸ (mem_cover _ _).mpr ⟨i,hx⟩))
  · intro t
    exact (displacement_ext id (fun i => (hv t i).le) (S (restrict t)).valid_span
      (hdR t) (S (restrict t)).disjoint (hc t)).trans (hm (restrict t))
  · intro t
    exact (displacement_ext γ (fun i => (hv t i).le) (S (restrict t)).valid_span
      (hdR t) (S (restrict t)).disjoint (hc t)).trans (hbal (restrict t))

end WellNestedWordProblem.MCFG.RankThree

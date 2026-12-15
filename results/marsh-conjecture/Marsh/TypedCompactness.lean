import Marsh.DyadicEqualChords

/-!
# Compactness of finite chord types

Slots enumerate the tiles of each type, with the zero interval in all unused
slots. Their number is not bounded uniformly in the sequence. A nonzero
limiting chord bounds their number, while the microscopic packing estimate
controls all the mass of a type whose common chord vanishes.
-/

namespace Marsh.TypedCompactness

open Set Filter MeasureTheory
open scoped Topology BigOperators
open EqualChordMass

abbrev Endpoints := ℝ × ℝ

def span (I : Endpoints) : ℝ := I.2-I.1

def chord (B : ℝ → Endpoints) (I : Endpoints) : Endpoints := B I.2-B I.1

def totalChord {P : ℝ} (A : Packing P) (B : ℝ → Endpoints) : Endpoints :=
  ∑ I ∈ A.tiles, chord B I

theorem span_continuous : Continuous span := continuous_snd.sub continuous_fst

noncomputable def slot {P : ℝ} (A : Packing P) (k : ℕ) : Endpoints :=
  if h : k < A.tiles.card then (A.tiles.equivFin.symm ⟨k,h⟩).val else (0,0)

theorem slot_mem {P : ℝ} {A : Packing P} {k : ℕ} (h : k < A.tiles.card) : slot A k ∈ A.tiles := by
  simp [slot,h]

theorem slot_of_ge {P : ℝ} {A : Packing P} {k : ℕ} (h : A.tiles.card ≤ k) : slot A k = (0,0) := by
  simp [slot,h.not_gt]

private theorem lt_card_of_span_slot_pos {P : ℝ} {A : Packing P} {k : ℕ} (h : 0 < span (slot A k)) :
    k < A.tiles.card := by
  by_contra! hk
  rw [slot_of_ge hk] at h
  norm_num [span] at h

theorem exists_slot {P : ℝ} {A : Packing P} {I : Endpoints} (hI : I ∈ A.tiles) :
    ∃ k < A.tiles.card, slot A k = I := by
  let i := A.tiles.equivFin ⟨I,hI⟩
  exact ⟨i.val,i.isLt,by simp [slot,i.isLt,i]⟩

theorem span_slot_nonneg {P : ℝ} (A : Packing P) (k : ℕ) : 0 ≤ span (slot A k) := by
  rcases lt_or_ge k A.tiles.card with h | h
  · exact sub_nonneg.mpr (A.positive _ (slot_mem h)).le
  · simp [slot_of_ge h,span]

theorem span_slot_le_mass {P : ℝ} (A : Packing P) (k : ℕ) : span (slot A k) ≤ A.mass := by
  rcases lt_or_ge k A.tiles.card with h | h
  · exact Finset.single_le_sum (f := span) (fun I hi => sub_nonneg.mpr (A.positive I hi).le)
      (slot_mem h)
  · simpa [slot_of_ge h,span] using A.mass_nonneg

theorem mass_le {P : ℝ} (A : Packing P) (hP : 0 ≤ P) : A.mass ≤ P := by
  have cap := measureReal_mono (μ := volume) A.cover_subset measure_Icc_lt_top.ne
  simpa only [A.volume_cover,Real.volume_real_Icc_of_le hP,sub_zero] using cap

theorem sum_slots {P : ℝ} {E : Type*} [AddCommMonoid E] (A : Packing P) {m : ℕ}
    (hm : A.tiles.card ≤ m) (f : Endpoints → E) (f₀ : f (0,0) = 0) :
    ∑ k ∈ Finset.range m, f (slot A k) = ∑ I ∈ A.tiles, f I := by
  have eq : ∑ k ∈ Finset.range A.tiles.card, f (slot A k) = ∑ k ∈ Finset.range m, f (slot A k) := by
    apply Finset.sum_subset (Finset.range_mono hm)
    intro k _ hk
    have h : A.tiles.card ≤ k := le_of_not_gt (fun h => hk (Finset.mem_range.mpr h))
    rw [slot_of_ge h,f₀]
  rw [← eq,← Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ i : Fin A.tiles.card, f (A.tiles.equivFin.symm i).val := by
      apply Finset.sum_congr rfl
      exact fun i _ => by simp [slot,i.isLt]
    _ = ∑ I : A.tiles, f I.val := A.tiles.equivFin.symm.sum_comp (fun I => f I.val)
    _ = _ := Finset.sum_coe_sort A.tiles f

theorem norm_totalChord_le {P K : ℝ} (A : Packing P) (B : ℝ → Endpoints)
    (lip : ∀ I ∈ A.tiles, ‖chord B I‖ ≤ K*span I) :
    ‖totalChord A B‖ ≤ K*A.mass := by
  refine (norm_sum_le A.tiles (chord B)).trans ?_
  rw [Packing.mass,Finset.mul_sum]
  exact Finset.sum_le_sum lip

/-- One subsequence works for all coordinates of a countable array.
The result also covers all rational times, types, and slot indices at once. -/
theorem compact_array {ι : Type*} [Countable ι] (a : ℕ → ι → Endpoints)
    (R : ℝ) (bound : ∀ n i, ‖a n i‖ ≤ R) :
    ∃ (φ : ℕ → ℕ) (b : ι → Endpoints), StrictMono φ ∧
      ∀ i, Tendsto (fun n => a (φ n) i) atTop (𝓝 (b i)) := by
  have h := isCompact_pi_infinite (fun _ : ι => isCompact_closedBall (0 : Endpoints) R)
  obtain ⟨b,_,φ,hφ,lim⟩ := h.tendsto_subseq (x := a) (fun n i => by
    simpa [Metric.mem_closedBall,dist_zero_right] using bound n i)
  exact ⟨φ,b,hφ,fun i => tendsto_pi_nhds.mp lim i⟩

private theorem slot_norm {P : ℝ} (hP : 0 ≤ P) (A : Packing P) (k : ℕ) : ‖slot A k‖ ≤ P := by
  rcases lt_or_ge k A.tiles.card with h | h
  · have hw := A.within _ (slot_mem h)
    have hl := (A.positive _ (slot_mem h)).le
    change max |(slot A k).1| |(slot A k).2| ≤ P
    rw [abs_of_nonneg hw.1,abs_of_nonneg (hw.1.trans hl)]
    exact max_le (hl.trans hw.2) hw.2
  · simpa [slot_of_ge h] using hP

/-- Simultaneous extraction of all chord prototypes and both endpoints in
all slots, allowing arbitrary many slots before passing to the limit. -/
theorem extract_snapshots {τ : Type*} [Countable τ] {q : ℕ} {P R : ℝ} (hP : 0 ≤ P)
    (A : ℕ → τ → Fin q → Packing P) (v : ℕ → τ → Fin q → Endpoints)
    (bound : ∀ n t i, ‖v n t i‖ ≤ R) :
    ∃ (φ : ℕ → ℕ) (V : τ → Fin q → Endpoints) (X : τ → Fin q → ℕ → Endpoints),
      StrictMono φ ∧ (∀ t i, Tendsto (fun n => v (φ n) t i) atTop (𝓝 (V t i))) ∧
      ∀ t i k, Tendsto (fun n => slot (A (φ n) t i) k) atTop (𝓝 (X t i k)) := by
  let data (n : ℕ) (s : (τ × Fin q) × Option ℕ) : Endpoints :=
    match s.2 with
    | none => v n s.1.1 s.1.2
    | some k => slot (A n s.1.1 s.1.2) k
  have h n s : ‖data n s‖ ≤ max R P := by
    rcases s with ⟨⟨t,i⟩,_ | k⟩
    · exact (bound n t i).trans (le_max_left ..)
    · exact (slot_norm hP (A n t i) k).trans (le_max_right ..)
  obtain ⟨φ,b,hφ,lim⟩ := compact_array data (max R P) h
  exact ⟨φ,fun t i => b ((t,i),none), fun t i k => b ((t,i),some k),hφ,
    fun t i => lim ((t,i),none),fun t i k => lim ((t,i),some k)⟩

/-- A nonzero limiting prototype bounds the number of slots *of that type*.
Only the total parameter capacity and a uniform upper bound for the chord
per unit length enter the estimate. -/
theorem bounded_cards {P K : ℝ} (hP : 0 ≤ P) (hK : 0 ≤ K)
    (A : ℕ → Packing P) {v : ℕ → Endpoints} {u : Endpoints}
    (hv : Tendsto v atTop (𝓝 u)) (hn : u ≠ 0)
    (lip : ∀ n I, I ∈ (A n).tiles → ‖v n‖ ≤ K*span I) :
    ∃ M : ℕ, ∀ᶠ n in atTop, (A n).tiles.card ≤ M := by
  let d := ‖u‖/2
  have hd : 0 < d := half_pos (norm_pos_iff.mpr hn)
  obtain ⟨M,hM⟩ := exists_nat_gt (K*P/d)
  refine ⟨M,?_⟩
  filter_upwards [hv.norm.eventually_const_lt (show d < ‖u‖ from half_lt_self (norm_pos_iff.mpr hn))]
    with n hdn
  have len : (A n).tiles.card*d ≤ K*(A n).mass := by
    have h := Finset.sum_le_sum (s := (A n).tiles) (fun I hi => hdn.le.trans (lip n I hi))
    simpa only [Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,Packing.mass,span] using h
  have hc := len.trans (mul_le_mul_of_nonneg_left (mass_le _ hP) hK)
  exact_mod_cast (((le_div_iff₀ hd).mpr hc).trans hM.le)

/-- All mass, chord contribution, and intervals longer than any prescribed
positive threshold are captured in a fixed finite prefix. The bound is
allowed to depend on the time and the limiting chord type. -/
structure ClassLimit {P : ℝ} (A : ℕ → Packing P) (B : ℕ → ℝ → Endpoints)
    (B₀ : ℝ → Endpoints) (X : ℕ → Endpoints) (m : ℕ) : Prop where
  tail : ∀ d > 0, ∀ᶠ n in atTop, ∀ k ≥ m, span (slot (A n) k) < d
  mass : Tendsto (fun n => (A n).mass) atTop (𝓝 (∑ k ∈ Finset.range m, span (X k)))
  displacement : Tendsto (fun n => totalChord (A n) (B n)) atTop
    (𝓝 (∑ k ∈ Finset.range m, chord B₀ (X k)))

theorem exists_classLimit {P K : ℝ} (hP : 0 ≤ P) (hK : 0 ≤ K)
    (A : ℕ → Packing P) (B : ℕ → ℝ → Endpoints) (B₀ : ℝ → Endpoints)
    {v : ℕ → Endpoints} {u : Endpoints} {X : ℕ → Endpoints}
    (hv : Tendsto v atTop (𝓝 u)) (hx : ∀ k, Tendsto (fun n => slot (A n) k) atTop (𝓝 (X k)))
    (hc : ∀ k, Tendsto (fun n => chord (B n) (slot (A n) k)) atTop (𝓝 (chord B₀ (X k))))
    (same : ∀ n I, I ∈ (A n).tiles → chord (B n) I = v n)
    (lip : ∀ n I, I ∈ (A n).tiles → ‖chord (B n) I‖ ≤ K*span I)
    (micro : u = 0 → Tendsto (fun n => (A n).mass) atTop (𝓝 0)) :
    ∃ m, ClassLimit A B B₀ X m := by
  by_cases hu : u = 0
  · have hmass := micro hu
    have htot : Tendsto (fun n => totalChord (A n) (B n)) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using hmass.const_mul K)
      · exact fun n => norm_nonneg _
      · exact fun n => norm_totalChord_le _ _ (lip n)
    refine ⟨0,?_,by simpa using hmass,by simpa using htot⟩
    intro d hd
    filter_upwards [hmass.eventually_lt_const hd] with n hn
    exact fun k _ => (span_slot_le_mass _ _).trans_lt hn
  · obtain ⟨m,hm⟩ := bounded_cards hP hK A hv hu (fun n I hi => (same n I hi) ▸ lip n I hi)
    refine ⟨m,?_,?_,?_⟩
    · intro d hd
      filter_upwards [hm] with n hn
      exact fun k hk => by simpa [slot_of_ge (hn.trans hk),span] using hd
    · have h := tendsto_finsetSum (Finset.range m) (fun k _ => (span_continuous.tendsto _).comp (hx k))
      apply h.congr'
      filter_upwards [hm] with n hn
      exact sum_slots (A n) hn span (by simp [span])
    · apply (tendsto_finsetSum (Finset.range m) (fun k _ => hc k)).congr'
      filter_upwards [hm] with n hn
      exact sum_slots (A n) hn (chord (B n)) (by simp [chord])

theorem positive_slot_chord {P : ℝ} (A : ℕ → Packing P) (B : ℕ → ℝ → Endpoints)
    (B₀ : ℝ → Endpoints) {u I : Endpoints} {v : ℕ → Endpoints} (k : ℕ)
    (hx : Tendsto (fun n => slot (A n) k) atTop (𝓝 I))
    (hv : Tendsto v atTop (𝓝 u))
    (hc : Tendsto (fun n => chord (B n) (slot (A n) k)) atTop (𝓝 (chord B₀ I)))
    (same : ∀ n J, J ∈ (A n).tiles → chord (B n) J = v n) (pos : 0 < span I) :
    chord B₀ I = u := by
  have hp := ((span_continuous.tendsto _).comp hx).eventually_const_lt pos
  apply tendsto_nhds_unique hc (hv.congr' ?_)
  filter_upwards [hp] with n hn
  by_cases hi : k < (A n).tiles.card
  · exact (same n _ (slot_mem hi)).symm
  · simp [slot_of_ge (le_of_not_gt hi),span] at hn

/-- Lifted containment on the circle uses shifts `-1,0,1`. With `{0}`
the same predicate is ordinary real interval containment. -/
def Contains (D : Finset ℝ) (old new : Endpoints) : Prop :=
  ∃ d ∈ D, new.1 ≤ old.1+d ∧ old.2+d ≤ new.2

theorem Contains.span_le {D : Finset ℝ} {old new : Endpoints} (h : Contains D old new) :
    span old ≤ span new := by
  obtain ⟨d,_,hl,hr⟩ := h
  dsimp [span]
  linarith

theorem contains_limit {D : Finset ℝ} {old new : ℕ → Endpoints} {I J : Endpoints}
    (ho : Tendsto old atTop (𝓝 I)) (hn : Tendsto new atTop (𝓝 J))
    (h : ∃ᶠ n in atTop, Contains D (old n) (new n)) : Contains D I J := by
  obtain ⟨d,hd,hf⟩ := D.frequently_exists.mp h
  exact ⟨d,hd,le_of_tendsto_of_tendsto_of_frequently ((continuous_fst.tendsto J).comp hn) (((continuous_fst.tendsto I).comp ho).add_const d)
    (hf.mono (fun _ hn => hn.1)),le_of_tendsto_of_tendsto_of_frequently (((continuous_snd.tendsto I).comp ho).add_const d) ((continuous_snd.tendsto J).comp hn)
    (hf.mono (fun _ hn => hn.2))⟩

/-- A fixed surviving old slot has a *single* surviving later container.
Finite limiting prefixes and the uniform small-tail property allow selection
of a constant type and slot from the potentially unbounded later families. -/
theorem select_container {P : ℝ} {q : ℕ} (D : Finset ℝ) {old : ℕ → Endpoints}
    {I : Endpoints} (ho : Tendsto old atTop (𝓝 I)) (hI : 0 < span I)
    (A : ℕ → Fin q → Packing P) (m : Fin q → ℕ) (X : Fin q → ℕ → Endpoints)
    (tail : ∀ i d, 0 < d → ∀ᶠ n in atTop, ∀ k ≥ m i, span (slot (A n i) k) < d)
    (hx : ∀ i k, Tendsto (fun n => slot (A n i) k) atTop (𝓝 (X i k)))
    (nest : ∀ᶠ n in atTop, ∃ i J, J ∈ (A n i).tiles ∧ Contains D (old n) J) :
    ∃ i k, k < m i ∧ 0 < span (X i k) ∧ Contains D I (X i k) := by
  let d := span I / 2
  have hd : 0 < d := half_pos hI
  have hp := ((span_continuous.tendsto _).comp ho).eventually_const_lt (show d < _ from half_lt_self hI)
  have ht := Filter.eventually_all.mpr (fun i => tail i d hd)
  have occ : ∀ᶠ n in atTop, ∃ i : Fin q, ∃ k ∈ Finset.range (m i), Contains D (old n) (slot (A n i) k) := by
    filter_upwards [hp,ht,nest] with n h₁ h₂ h₃
    obtain ⟨i,J,hJ,hc⟩ := h₃
    obtain ⟨k,_,he⟩ := exists_slot hJ
    refine ⟨i,k,Finset.mem_range.mpr ?_,he ▸ hc⟩
    by_contra! hk
    have hlt := h₂ i k hk
    rw [he] at hlt
    exact (h₁.trans_le hc.span_le).not_gt hlt
  obtain ⟨i,hf⟩ := Filter.frequently_exists.mp occ.frequently
  obtain ⟨k,hk,hfreq⟩ := (Finset.range (m i)).frequently_exists.mp hf
  have h := contains_limit ho (hx i k) hfreq
  exact ⟨i,k,Finset.mem_range.mp hk,hI.trans_le h.span_le,h⟩

/-- The interiors stay disjoint under all listed translations. -/
def Separated (D : Finset ℝ) (I J : Endpoints) : Prop :=
  ∀ d ∈ D, I.2+d ≤ J.1 ∨ J.2 ≤ I.1+d

theorem separated_limit {D : Finset ℝ} {a b : ℕ → Endpoints} {I J : Endpoints}
    (ha : Tendsto a atTop (𝓝 I)) (hb : Tendsto b atTop (𝓝 J))
    (h : ∀ᶠ n in atTop, Separated D (a n) (b n)) : Separated D I J := by
  intro d hd
  have hh := h.frequently.mono fun n hn => hn d hd
  rcases frequently_or_distrib.mp hh with l | r
  · exact Or.inl (le_of_tendsto_of_tendsto_of_frequently
      (((continuous_snd.tendsto I).comp ha).add_const d) ((continuous_fst.tendsto J).comp hb) l)
  · exact Or.inr (le_of_tendsto_of_tendsto_of_frequently ((continuous_snd.tendsto J).comp hb)
      (((continuous_fst.tendsto I).comp ha).add_const d) r)

private theorem slot_eq_iff {P : ℝ} {A : Packing P} {k l : ℕ}
    (hk : k < A.tiles.card) (hl : l < A.tiles.card) (h : slot A k = slot A l) : k = l := by
  have eq : A.tiles.equivFin.symm ⟨k,hk⟩ = A.tiles.equivFin.symm ⟨l,hl⟩ := Subtype.ext (by
    simpa only [slot,dite_eq_left hk,dite_eq_left hl] using h)
  exact congrArg Fin.val (A.tiles.equivFin.symm.injective eq)

/-- A finite family on the circle, written on the real lift. Every
interval starts in `[0,1]` and has length at most one half. The family
retains both its chord types and the boundaries of touching tiles. -/
structure Configuration (q : ℕ) (D : Finset ℝ) (B : ℝ → Endpoints) (t : ℝ)
    (residual : Endpoints := 0) where
  row : Fin q → Packing 2
  value : Fin q → Endpoints
  start : ∀ i I, I ∈ (row i).tiles → I.1 ≤ 1
  short : ∀ i I, I ∈ (row i).tiles → span I ≤ 1/2
  common : ∀ i I, I ∈ (row i).tiles → chord B I = value i
  disjoint : ∀ i j I J, I ∈ (row i).tiles → J ∈ (row j).tiles →
    (i ≠ j ∨ I ≠ J) → Separated D I J
  mass : ∑ i, (row i).mass = t
  neutral : ∑ i, totalChord (row i) B = residual

/-- Every individual tile must lie in one later tile. -/
def Nested {q : ℕ} {D : Finset ℝ} {B B' : ℝ → Endpoints} {s t : ℝ} {z w : Endpoints}
    (a : Configuration q D B s z) (b : Configuration q D B' t w) : Prop :=
  ∀ i I, I ∈ (a.row i).tiles → ∃ j J, J ∈ (b.row j).tiles ∧ Contains D I J

private theorem slot_dom {q D B t z} (A : Configuration q D B t z) (i : Fin q) (k : ℕ) :
    0 ≤ (slot (A.row i) k).1 ∧ (slot (A.row i) k).1 ≤ 1 ∧
    (slot (A.row i) k).2 ≤ 2 ∧ 0 ≤ span (slot (A.row i) k) ∧ span (slot (A.row i) k) ≤ 1/2 := by
  rcases lt_or_ge k (A.row i).tiles.card with h | h
  · have hm := slot_mem h
    have hw := (A.row i).within _ hm
    exact ⟨hw.1,A.start _ _ hm,hw.2,span_slot_nonneg ..,A.short _ _ hm⟩
  · norm_num [slot_of_ge h,span]

private theorem lim_dom {q : ℕ} {D : Finset ℝ} {B : ℕ → ℝ → Endpoints} {t : ℕ → ℝ} {z : ℕ → Endpoints} (A : ∀ n : ℕ, Configuration q D (B n) (t n) (z n))
    (i : Fin q) (k : ℕ) {I : Endpoints} (lim : Tendsto (fun n => slot ((A n).row i) k) atTop (𝓝 I)) :
    0 ≤ I.1 ∧ I.1 ≤ 1 ∧ I.2 ≤ 2 ∧ 0 ≤ span I ∧ span I ≤ 1/2 := by
  have spanlim := (span_continuous.tendsto _).comp lim
  exact ⟨ge_of_tendsto' ((continuous_fst.tendsto I).comp lim) (fun n => (slot_dom (A n) i k).1),
    le_of_tendsto' ((continuous_fst.tendsto I).comp lim) (fun n => (slot_dom (A n) i k).2.1),
    le_of_tendsto' ((continuous_snd.tendsto I).comp lim) (fun n => (slot_dom (A n) i k).2.2.1),
    ge_of_tendsto' spanlim (fun n => (slot_dom (A n) i k).2.2.2.1),
    le_of_tendsto' spanlim (fun n => (slot_dom (A n) i k).2.2.2.2)⟩

private theorem lim_sep {q : ℕ} {D : Finset ℝ} {B : ℕ → ℝ → Endpoints} {t : ℕ → ℝ} {z : ℕ → Endpoints} (A : ∀ n : ℕ, Configuration q D (B n) (t n) (z n))
    {i j : Fin q} {k l : ℕ} {I J : Endpoints}
    (hi : Tendsto (fun n => slot ((A n).row i) k) atTop (𝓝 I))
    (hj : Tendsto (fun n => slot ((A n).row j) l) atTop (𝓝 J))
    (hI : 0 < span I) (hJ : 0 < span J) (ne : i ≠ j ∨ k ≠ l) : Separated D I J := by
  have hp := ((span_continuous.tendsto _).comp hi).eventually_const_lt hI
  have hq := ((span_continuous.tendsto _).comp hj).eventually_const_lt hJ
  apply separated_limit hi hj
  filter_upwards [hp,hq] with n h₁ h₂
  have hk := lt_card_of_span_slot_pos (A := (A n).row i) (k := k) h₁
  have hl := lt_card_of_span_slot_pos (A := (A n).row j) (k := l) h₂
  apply (A n).disjoint i j _ _ (slot_mem hk) (slot_mem hl)
  rcases eq_or_ne i j with rfl | h
  · exact Or.inr (fun e => (ne.resolve_left (not_not.mpr rfl)) (slot_eq_iff hk hl e))
  · exact Or.inl h

noncomputable def live (m : ℕ) (X : ℕ → Endpoints) : Finset Endpoints :=
  ((Finset.range m).filter (fun k => 0 < span (X k))).image X

theorem mem_live {m : ℕ} {X : ℕ → Endpoints} {I : Endpoints} :
    I ∈ live m X ↔ ∃ k < m, 0 < span (X k) ∧ X k = I := by
  simp only [live,Finset.mem_image,Finset.mem_filter,Finset.mem_range]
  grind

private theorem separated_ne {D : Finset ℝ} (h₀ : 0 ∈ D) {I J : Endpoints}
    (hI : 0 < span I) (s : Separated D I J) : I ≠ J := by
  rintro rfl
  have := s 0 h₀
  dsimp [span] at hI
  rcases this with h | h <;> linarith

private theorem sum_live {E : Type*} [AddCommMonoid E] {m : ℕ} {X : ℕ → Endpoints}
    {D : Finset ℝ} (h₀ : 0 ∈ D) (nonneg : ∀ k, 0 ≤ span (X k))
    (sep : ∀ k l, k ≠ l → 0 < span (X k) → 0 < span (X l) → Separated D (X k) (X l))
    (f : Endpoints → E) (fz : ∀ I, span I = 0 → f I = 0) :
    ∑ I ∈ live m X, f I = ∑ k ∈ Finset.range m, f (X k) := by
  classical
  rw [live, Finset.sum_image]
  · apply Finset.sum_subset (Finset.filter_subset ..)
    intro k hk hk'
    have hz : ¬0 < span (X k) := fun h => hk' (Finset.mem_filter.mpr ⟨hk,h⟩)
    exact fz _ (le_antisymm (le_of_not_gt hz) (nonneg k))
  · intro k hk l hl h
    by_contra ne
    have h₁ := (Finset.mem_filter.mp hk).2
    have h₂ := (Finset.mem_filter.mp hl).2
    exact separated_ne h₀ h₁ (sep k l ne h₁ h₂) h

private noncomputable def livePacking {D : Finset ℝ} (h₀ : 0 ∈ D) (m : ℕ) (X : ℕ → Endpoints)
    (dom : ∀ k, 0 ≤ (X k).1 ∧ (X k).2 ≤ 2)
    (sep : ∀ k l, k ≠ l → 0 < span (X k) → 0 < span (X l) → Separated D (X k) (X l)) : Packing 2 where
  tiles := live m X
  positive := by
    intro I hi
    obtain ⟨k,_,hp,rfl⟩ := mem_live.mp hi
    exact sub_pos.mp hp
  within := by
    intro I hi
    obtain ⟨k,_,_,rfl⟩ := mem_live.mp hi
    exact dom k
  disjoint := by
    intro I hI J hJ ne
    obtain ⟨k,_,hp,rfl⟩ := mem_live.mp hI
    obtain ⟨l,_,hq,rfl⟩ := mem_live.mp hJ
    have s := sep k l (fun h => ne (congrArg X h)) hp hq 0 h₀
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases s with h | h <;> linarith [hx.1,hx.2,hy.1,hy.2]

/-- A limiting family is tied to one common subsequence, including the
endpoints of each old slot and uniform control of all unlisted long tiles.
This data can be used at two observation times in the same sequence. -/
def SlotConvergence {τ : Type*} {q : ℕ} {D : Finset ℝ} {time : τ → ℝ} {times : ℕ → τ → ℝ}
    {B : ℕ → ℝ → Endpoints} {B₀ : ℝ → Endpoints} {residual : ℕ → τ → Endpoints}
    (A : ∀ n t, Configuration q D (B n) (times n t) (residual n t))
    (a : ∀ t, Configuration q D B₀ (time t)) (φ : ℕ → ℕ) : Prop :=
  ∃ (m : τ → Fin q → ℕ) (X : τ → Fin q → ℕ → Endpoints),
    (∀ t i k, Tendsto (fun n => slot ((A (φ n) t).row i) k) atTop (𝓝 (X t i k))) ∧
    (∀ t i, ((a t).row i).tiles = live (m t i) (X t i)) ∧
    (∀ t i, ClassLimit (fun n => (A (φ n) t).row i) (B ∘ φ) B₀ (X t i) (m t i)) ∧
    ∀ t i, ((a t).row i).tiles.Nonempty →
      Tendsto (fun n => (A (φ n) t).value i) atTop (𝓝 ((a t).value i))

/-- Compactness for countably many specified times. The input to the
measure-theoretic step is exactly the vanishing-mass estimate for types
whose prototype tends to zero along the selected subsequence. Each limiting
family is finite. Its cardinality can vary with the time. -/
theorem limit_chain {τ : Type*} [Countable τ] {q : ℕ} (D : Finset ℝ) (h₀ : 0 ∈ D)
    (time : τ → ℝ) (times : ℕ → τ → ℝ) (htimes : ∀ t, Tendsto (fun n => times n t) atTop (𝓝 (time t)))
    (before : τ → τ → Prop)
    (B : ℕ → ℝ → Endpoints) (B₀ : ℝ → Endpoints) {residual : ℕ → τ → Endpoints}
    (A : ∀ n t, Configuration q D (B n) (times n t) (residual n t)) {K R : ℝ} (hK : 0 ≤ K)
    (bound : ∀ n t i, ‖(A n t).value i‖ ≤ R)
    (lip : ∀ n t i I, I ∈ ((A n t).row i).tiles → ‖chord (B n) I‖ ≤ K*span I)
    (curveLimit : ∀ N : ℕ → ℕ, Tendsto N atTop atTop → ∀ (p : ℕ → Endpoints) (I : Endpoints),
      (∀ n, 0 ≤ (p n).1 ∧ (p n).1 ≤ (p n).2 ∧ (p n).2 ≤ 2) →
      Tendsto p atTop (𝓝 I) → Tendsto (fun n => chord (B (N n)) (p n)) atTop (𝓝 (chord B₀ I)))
    (micro : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ t i,
      Tendsto (fun n => (A (φ n) t).value i) atTop (𝓝 0) →
      Tendsto (fun n => ((A (φ n) t).row i).mass) atTop (𝓝 0))
    (nested : ∀ s t, before s t → ∀ᶠ n in atTop, Nested (A n s) (A n t))
    (hres : ∀ t, Tendsto (fun n => residual n t) atTop (𝓝 0) := by exact fun _ => tendsto_const_nhds) :
    ∃ (a : ∀ t, Configuration q D B₀ (time t)) (φ : ℕ → ℕ), StrictMono φ ∧
      SlotConvergence A a φ ∧ ∀ s t, before s t → Nested (a s) (a t) := by
  classical
  obtain ⟨φ,V,X,hφ,hV,hX⟩ := extract_snapshots (P := 2) (by norm_num)
    (fun n t => (A n t).row) (fun n t => (A n t).value) bound
  have C t i k : Tendsto (fun n => chord (B (φ n)) (slot ((A (φ n) t).row i) k)) atTop
      (𝓝 (chord B₀ (X t i k))) := by
    apply curveLimit φ hφ.tendsto_atTop _ _ _ (hX t i k)
    intro n
    have h := slot_dom (A (φ n) t) i k
    exact ⟨h.1,sub_nonneg.mp h.2.2.2.1,h.2.2.1⟩
  have cl t i : ∃ m, ClassLimit (fun n => (A (φ n) t).row i) (B ∘ φ) B₀ (X t i) m := by
    apply exists_classLimit (by norm_num) hK _ _ _ (hV t i) (hX t i) (C t i)
      (fun n => (A (φ n) t).common i) (fun n => lip (φ n) t i)
    exact fun hz => micro φ hφ t i (hz ▸ hV t i)
  choose m hm using cl
  have dom t i k := lim_dom (fun n => A (φ n) t) i k (hX t i k)
  have sep t i j k l := lim_sep (fun n => A (φ n) t) (hX t i k) (hX t j l)
  have rowSep t i k l (hne : k ≠ l) := fun hk hl => sep t i i k l hk hl (Or.inr hne)
  let rows t i := livePacking h₀ (m t i) (X t i) (fun k => ⟨(dom t i k).1,(dom t i k).2.2.1⟩) (rowSep t i)
  have member {t i I} : I ∈ (rows t i).tiles ↔ ∃ k < m t i, 0 < span (X t i k) ∧ X t i k = I := mem_live
  have hmass t i : (rows t i).mass = ∑ k ∈ Finset.range (m t i), span (X t i k) :=
    sum_live h₀ (fun k => (dom t i k).2.2.2.1) (rowSep t i) span (fun _ h => h)
  have hvec t i : totalChord (rows t i) B₀ = ∑ k ∈ Finset.range (m t i), chord B₀ (X t i k) :=
    sum_live h₀ (fun k => (dom t i k).2.2.2.1) (rowSep t i) (chord B₀)
      (fun I h => by simp [chord,sub_eq_zero.mp (show I.2-I.1 = 0 from h)])
  let a (t) : Configuration q D B₀ (time t) := {
    row := rows t
    value := V t
    start := by
      intro i I hi
      obtain ⟨k,_,_,rfl⟩ := member.mp hi
      exact (dom t i k).2.1
    short := by
      intro i I hi
      obtain ⟨k,_,_,rfl⟩ := member.mp hi
      exact (dom t i k).2.2.2.2
    common := by
      intro i I hi
      obtain ⟨k,_,hk,rfl⟩ := member.mp hi
      exact positive_slot_chord _ _ _ k (hX t i k) (hV t i) (C t i k)
        (fun n => (A (φ n) t).common i) hk
    disjoint := by
      intro i j I J hi hj ne
      obtain ⟨k,_,hp,rfl⟩ := member.mp hi
      obtain ⟨l,_,hq,rfl⟩ := member.mp hj
      apply sep t i j k l hp hq
      rcases eq_or_ne i j with rfl | h
      · exact Or.inr (fun eq => (ne.resolve_left (not_not.mpr rfl)) (congrArg (X t i) eq))
      · exact Or.inl h
    mass := by
      have lim := tendsto_finsetSum Finset.univ (fun i _ => (hm t i).mass)
      simp_rw [← hmass t] at lim
      exact tendsto_nhds_unique lim (((htimes t).comp hφ.tendsto_atTop).congr' (Eventually.of_forall
        fun n => (A (φ n) t).mass.symm))
    neutral := by
      have lim := tendsto_finsetSum Finset.univ (fun i _ => (hm t i).displacement)
      simp_rw [← hvec t] at lim
      exact tendsto_nhds_unique lim (((hres t).comp hφ.tendsto_atTop).congr' (Eventually.of_forall
        fun n => (A (φ n) t).neutral.symm))
  }
  refine ⟨a,φ,hφ,⟨m,X,hX,fun _ _ => rfl,hm,fun t i _ => hV t i⟩,?_⟩
  intro s t hst i I hI
  obtain ⟨k,_,hk,rfl⟩ := member.mp hI
  have occ : ∀ᶠ n in atTop, ∃ j J, J ∈ ((A (φ n) t).row j).tiles ∧
      Contains D (slot ((A (φ n) s).row i) k) J := by
    have hp := ((span_continuous.tendsto _).comp (hX s i k)).eventually_const_lt hk
    filter_upwards [hp,hφ.tendsto_atTop.eventually (nested s t hst)] with n hn hnest
    have h := lt_card_of_span_slot_pos (A := (A (φ n) s).row i) (k := k) hn
    exact hnest i _ (slot_mem h)
  obtain ⟨j,l,hl,hp,hc⟩ := select_container D (hX s i k) hk (fun n => (A (φ n) t).row) (m t) (X t)
    (fun j => (hm t j).tail) (hX t) occ
  exact ⟨j,X t j l,member.mpr ⟨l,hl,hp,rfl⟩,hc⟩

open DyadicEqualChords

private theorem point_limit {r : ℝ → ℝ} {U V L : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) (hL : 0 ≤ L)
    (endEq : r 1 = r 0) (radBound : ∀ x ∈ Icc 0 1, |r x| ≤ U)
    (radLip : ∀ a ∈ Icc 0 1, ∀ b ∈ Icc 0 1, a ≤ b → |r b-r a| ≤ V*(b-a))
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) {x : ℕ → ℝ} {y : ℝ}
    (hx : ∀ n, x n ∈ Icc 0 2) (lim : Tendsto x atTop (𝓝 y)) :
    Tendsto (fun n => perturbed r L (N n) (x n)) atTop (𝓝 (background r y)) := by
  obtain ⟨K,_,lip⟩ := lifted_uniform_lip hU hV (L := 0) le_rfl endEq radBound radLip
  have bg (a b) (ha : a ∈ Icc 0 2) (hb : b ∈ Icc 0 2) (hab : a ≤ b) :
      ‖background r b-background r a‖ ≤ K*(b-a) := by
    simpa [perturbed,background] using lip 0 a ha b hb hab
  have hy : y ∈ Icc 0 2 := isClosed_Icc.mem_of_tendsto lim (Eventually.of_forall hx)
  have err (n) : ‖background r (x n)-background r y‖ ≤ K*|x n-y| := by
    rcases le_total y (x n) with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact bg y _ hy (hx n) h
    · rw [abs_of_nonpos (sub_nonpos.mpr h),norm_sub_rev,neg_sub]
      exact bg _ y (hx n) hy h
  have hW : Tendsto (fun n => (2:ℝ)/(N n+1 : ℕ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (2:ℝ)).comp ((tendsto_add_atTop_nat 1).comp hN)
  have hz : Tendsto (fun n => |x n-y|) atTop (𝓝 0) := by simpa using (lim.sub_const y).abs
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (hW.const_mul L).add (hz.const_mul K)) (fun _ => norm_nonneg _)
  intro n
  apply (norm_sub_le_norm_sub_add_norm_sub _ (background r (x n)) _).trans
  simpa using add_le_add (perturbed_error (r := r) hL (N n) (hx n)) (err n)

/-- Compactness for the very same dyadic grids as the weighted-clock
estimate. Neither convergence of the varying finite families nor a
microscopic no-loss hypothesis is assumed. The countable time type can be
the rational observation times of the proof. For circular containment and
separation use the shifts `{-1,0,1}`. -/
theorem dyadic_limit_chain {τ : Type*} [Countable τ] {q : ℕ} (D : Finset ℝ) (h₀ : 0 ∈ D)
    (time : τ → ℝ) (times : ℕ → τ → ℝ) (htimes : ∀ t, Tendsto (fun n => times n t) atTop (𝓝 (time t)))
    (before : τ → τ → Prop) {r : ℝ → ℝ} (pieces : AffinePieces 1 r)
    {U V L : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) (hL : 0 ≤ L) (endEq : r 1 = r 0)
    (positive : ∀ x ∈ Icc 0 1, 1 ≤ r x) (radBound : ∀ x ∈ Icc 0 1, |r x| ≤ U)
    (radLip : ∀ a ∈ Icc 0 1, ∀ b ∈ Icc 0 1, a ≤ b → |r b-r a| ≤ V*(b-a))
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) {residual : ℕ → τ → Endpoints}
    (A : ∀ n t, Configuration q D (perturbed r L (N n)) (times n t) (residual n t))
    (nested : ∀ s t, before s t → ∀ᶠ n in atTop, Nested (A n s) (A n t))
    (hres : ∀ t, Tendsto (fun n => residual n t) atTop (𝓝 0) := by exact fun _ => tendsto_const_nhds) :
    ∃ (a : ∀ t, Configuration q D (background r) (time t)) (φ : ℕ → ℕ),
      StrictMono φ ∧ SlotConvergence A a φ ∧ ∀ s t, before s t → Nested (a s) (a t) := by
  classical
  obtain ⟨K,hK,lip⟩ := lifted_uniform_lip hU hV hL endEq radBound radLip
  let B n := perturbed r L (N n)
  have chordLip (n t i) (I : Endpoints) (hI : I ∈ ((A n t).row i).tiles) :
      ‖chord (B n) I‖ ≤ K*span I := by
    have hw := ((A n t).row i).within I hI
    have hl := (((A n t).row i).positive I hI).le
    exact lip _ _ ⟨hw.1,hl.trans hw.2⟩ _ ⟨hw.1.trans hl,hw.2⟩ hl
  have radius_ge (n x) (hx : x ∈ Icc 0 2) :
      1 ≤ liftRadius (fun u => r u + L*WeightedClock.Dyadic.height (N n+1) u) x := by
    rw [lift_eq]
    exact (positive _ (wrap_mem hx)).trans (le_add_of_nonneg_right
      (mul_nonneg hL (WeightedClock.Dyadic.height_nonneg ..)))
  have chpos (n t i) (I : Endpoints) (hI : I ∈ ((A n t).row i).tiles) : 0 < ‖chord (B n) I‖ := by
    have hw := ((A n t).row i).within I hI
    have hl := ((A n t).row i).positive I hI
    have hs := (A n t).short i I hI
    dsimp [span] at hs
    have h := radial_chord_lower (by positivity : 0 < 2*Real.pi) hl.le
      (by nlinarith only [mul_le_mul_of_nonneg_left hs Real.pi_pos.le])
      (radius_ge n _ ⟨hw.1,hl.le.trans hw.2⟩) (radius_ge n _ ⟨hw.1.trans hl.le,hw.2⟩)
    exact (mul_pos (by positivity) (sub_pos.mpr hl)).trans_le h
  let A' (n t) : Configuration q D (B n) (times n t) (residual n t) := {
    A n t with
    value := fun i => if ((A n t).row i).tiles.Nonempty then (A n t).value i else (1,0)
    common := by
      intro i I hI
      simpa [show ((A n t).row i).tiles.Nonempty from ⟨I,hI⟩] using (A n t).common i I hI
  }
  have hnon n t i : (A' n t).value i ≠ 0 := by
    by_cases h : ((A n t).row i).tiles.Nonempty
    · obtain ⟨I,hI⟩ := h
      have v := norm_pos_iff.mp (chpos n t i I hI)
      change chord (perturbed r L (N n)) I ≠ 0 at v
      rw [(A n t).common i I hI] at v
      simpa [A',show ((A n t).row i).tiles.Nonempty from ⟨I,hI⟩] using v
    · simp [A',h]
  have hbound n t i : ‖(A' n t).value i‖ ≤ max (K*(1/2)) 1 := by
    by_cases h : ((A n t).row i).tiles.Nonempty
    · obtain ⟨I,hI⟩ := h
      have hc := (chordLip n t i I hI).trans (mul_le_mul_of_nonneg_left ((A n t).short i I hI) hK)
      change ‖chord (perturbed r L (N n)) I‖ ≤ _ at hc
      rw [(A n t).common i I hI] at hc
      simpa [A',show ((A n t).row i).tiles.Nonempty from ⟨I,hI⟩] using
        hc.trans (le_max_left (K*(1/2)) 1)
    · simp [A',h,Prod.norm_def]
  obtain ⟨a,φ,hφ,conv,nest⟩ := limit_chain D h₀ time times htimes before B (background r) A' hK hbound chordLip
    (fun σ hσ p I hp hlim => by
      have hr := point_limit hU hV hL endEq radBound radLip (N ∘ σ) (hN.comp hσ)
        (x := fun n => (p n).2) (fun n => ⟨(hp n).1.trans (hp n).2.1,(hp n).2.2⟩)
        ((continuous_snd.tendsto I).comp hlim)
      have hl := point_limit hU hV hL endEq radBound radLip (N ∘ σ) (hN.comp hσ)
        (x := fun n => (p n).1) (fun n => ⟨(hp n).1,(hp n).2.1.trans (hp n).2.2⟩)
        ((continuous_fst.tendsto I).comp hlim)
      exact hr.sub hl)
    (fun σ hσ t i hz => by
      apply approximate_circle_chords_along pieces hU hV hL positive radBound radLip (N ∘ σ)
        (hN.comp hσ.tendsto_atTop) (fun n => (A' (σ n) t).row i) (fun n => (A' (σ n) t).value i)
        (fun _ => 0) hz (fun n => hnon _ _ _) tendsto_const_nhds (fun _ => le_rfl) (by norm_num)
        (fun n => (A' (σ n) t).start i) (fun n => (A' (σ n) t).short i)
      intro n I hI
      change ‖chord (B (σ n)) I - (A' (σ n) t).value i‖ ≤ 0*_
      rw [(A' (σ n) t).common _ _ hI]
      simp) (fun s t h => nested s t h) hres
  obtain ⟨m,X,hX,rows,cl,ch⟩ := conv
  refine ⟨a,φ,hφ,⟨m,X,hX,rows,cl,?_⟩,nest⟩
  intro t i occupied
  obtain ⟨I,hi⟩ := occupied
  have htile := hi
  rw [rows t i] at htile
  obtain ⟨k,_,hp,_⟩ := mem_live.mp htile
  have pos := ((span_continuous.tendsto _).comp (hX t i k)).eventually_const_lt hp
  apply (ch t i ⟨I,hi⟩).congr'
  filter_upwards [pos] with n hpos
  have hk := lt_card_of_span_slot_pos (A := (A (φ n) t).row i) (k := k) hpos
  simp [A',show ((A (φ n) t).row i).tiles.Nonempty from ⟨_,slot_mem hk⟩]

end Marsh.TypedCompactness

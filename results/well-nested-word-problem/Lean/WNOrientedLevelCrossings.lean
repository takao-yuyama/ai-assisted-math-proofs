import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-! The oriented count of transverse level crossings of a real-valued path. -/

namespace WellNestedWordProblem.Geometry.LevelCrossing

open Set
open scoped BigOperators

noncomputable section

/-- At a transverse crossing, the height has strict opposite signs relative to the level
immediately before and after the crossing. The positive direction increases the height. -/
def crossesAt (f : ℝ → ℝ) (level t : ℝ) (up : Bool) : Prop :=
  f t = level ∧ ∃ a < t, ∃ b > t,
    (∀ s ∈ Ioo a t, if up then f s < level else level < f s) ∧
    (∀ s ∈ Ioo t b, if up then level < f s else f s < level)

def TransverseAt (f : ℝ → ℝ) (level t : ℝ) : Prop :=
  crossesAt f level t true ∨ crossesAt f level t false

/-- Signed multiplicity at an isolated transverse crossing. -/
def sign (f : ℝ → ℝ) (level t : ℝ) : ℤ := by
  classical
  exact if crossesAt f level t true then 1 else if crossesAt f level t false then -1 else 0

def side (level height : ℝ) : ℤ := if level < height then 1 else 0

/-- Endpoint formula for the signed intersection number of a transverse arc. -/
def index (f : ℝ → ℝ) (level a b : ℝ) : ℤ := side level (f b) - side level (f a)

private theorem not_crossesAt_true {f : ℝ → ℝ} {level t : ℝ}
    (down : crossesAt f level t false) : ¬ crossesAt f level t true := by
  intro up
  obtain ⟨_, a, ha, _, _, left, _⟩ := down
  obtain ⟨_, a', ha', _, _, left', _⟩ := up
  obtain ⟨s, hs, hst⟩ := exists_between (max_lt ha ha')
  have hdown := left s ⟨(le_max_left a a').trans_lt hs, hst⟩
  have hup := left' s ⟨(le_max_right a a').trans_lt hs, hst⟩
  exact (not_lt_of_gt hup) hdown

private theorem unique_hit_near_crossing {f : ℝ → ℝ} {level t a b : ℝ} {up : Bool}
    (left : ∀ s ∈ Ioo a t, if up then f s < level else level < f s)
    (right : ∀ s ∈ Ioo t b, if up then level < f s else f s < level)
    {s : ℝ} (hs : s ∈ Ioo a b) (hit : f s = level) : s = t := by
  rcases lt_trichotomy s t with h | h | h
  · have sign := left s ⟨hs.1, h⟩
    rw [hit] at sign
    cases up <;> simp at sign
  · exact h
  · have sign := right s ⟨h, hs.2⟩
    rw [hit] at sign
    cases up <;> simp at sign

private theorem near_crossing {f : ℝ → ℝ} {level t : ℝ} (transverse : TransverseAt f level t) :
    ∃ a < t, ∃ b > t,
      (∀ s ∈ Ioo a b, f s = level → s = t) ∧
      ∀ u ∈ Ioo a t, ∀ w ∈ Ioo t b, sign f level t = index f level u w := by
  classical
  rcases transverse with up | down
  · have positive : sign f level t = 1 := by simp [sign, up]
    obtain ⟨_, a, ha, b, hb, left, right⟩ := up
    refine ⟨a, ha, b, hb, fun _ hs => unique_hit_near_crossing (up := true) left right hs, ?_⟩
    intro u hu w hw
    have lower : f u < level := left u hu
    have higher : level < f w := right w hw
    simp [positive, index, side, higher, not_lt_of_gt lower]
  · have negative : sign f level t = -1 := by simp [sign, down, not_crossesAt_true down]
    obtain ⟨_, a, ha, b, hb, left, right⟩ := down
    refine ⟨a, ha, b, hb, fun _ hs => unique_hit_near_crossing (up := false) left right hs, ?_⟩
    intro u hu w hw
    have higher : level < f u := left u hu
    have lower : f w < level := right w hw
    simp [negative, index, side, higher, not_lt_of_gt lower]

/-- The side of a level is constant on any preconnected set that avoids the level. -/
theorem side_eq_of_no_hit {Y : Type*} [TopologicalSpace Y] {f : Y → ℝ} {U : Set Y}
    {level : ℝ} {a b : Y} (connected : IsPreconnected U) (cont : ContinuousOn f U)
    (noHit : ∀ y ∈ U, f y ≠ level) (haU : a ∈ U) (hbU : b ∈ U) :
    side level (f a) = side level (f b) := by
  by_cases ha : level < f a <;> by_cases hb : level < f b
  · simp [side, ha, hb]
  · obtain ⟨x, hx, he⟩ := connected.intermediate_value hbU haU cont ⟨le_of_not_gt hb, ha.le⟩
    exact (noHit x hx he).elim
  · obtain ⟨x, hx, he⟩ := connected.intermediate_value haU hbU cont ⟨le_of_not_gt ha, hb.le⟩
    exact (noHit x hx he).elim
  · simp [side, ha, hb]

/-- Transversality and compactness make the parameters of intersection finite. -/
theorem finite_hits {f : ℝ → ℝ} {level a b : ℝ} (cont : Continuous f)
    (ends : f a ≠ level ∧ f b ≠ level)
    (transverse : ∀ t ∈ Ioo a b, f t = level → TransverseAt f level t) :
    {t ∈ Ioo a b | f t = level}.Finite := by
  have eq : {t ∈ Ioo a b | f t = level} = Icc a b ∩ f ⁻¹' {level} := by
    ext t
    constructor
    · rintro ⟨⟨lo, hi⟩, hit⟩
      exact ⟨⟨lo.le, hi.le⟩, hit⟩
    · rintro ⟨⟨lo, hi⟩, hit⟩
      change f t = level at hit
      exact ⟨⟨lt_of_le_of_ne lo (fun eq => ends.1 (eq ▸ hit)),
        lt_of_le_of_ne hi (fun eq => ends.2 (eq ▸ hit))⟩, hit⟩
  have compact : IsCompact {t ∈ Ioo a b | f t = level} := by
    rw [eq]
    exact isCompact_Icc.inter_right (isClosed_singleton.preimage cont)
  apply compact.finite
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  rintro t ⟨ht, hit⟩
  obtain ⟨l, hl, r, hr, unique, _⟩ := near_crossing (transverse t ht hit)
  refine ⟨Ioo l r, isOpen_Ioo, ?_⟩
  ext s
  constructor
  · rintro ⟨hs, _, le⟩
    exact mem_singleton_iff.mpr (unique s hs le)
  · rintro hs
    obtain rfl := mem_singleton_iff.mp hs
    exact ⟨⟨hl, hr⟩, ht, hit⟩

/-- Summing the local signs at all the transverse hits gives the difference of endpoint sides. -/
theorem sum_sign_eq_index {f : ℝ → ℝ} {level a b : ℝ} (hits : Finset ℝ)
    (ab : a ≤ b) (cont : Continuous f) (ends : f a ≠ level ∧ f b ≠ level)
    (transverse : ∀ t ∈ Ioo a b, f t = level → TransverseAt f level t)
    (listed : ∀ t, t ∈ hits ↔ t ∈ Ioo a b ∧ f t = level) :
    (∑ t ∈ hits, sign f level t) = index f level a b := by
  classical
  induction hits using Finset.strongInductionOn generalizing a with
  | _ hits ih =>
    by_cases nonempty : hits.Nonempty
    · let t := hits.min' nonempty
      have ht : t ∈ hits := hits.min'_mem nonempty
      obtain ⟨⟨a_lt_t, tb⟩, hit⟩ := (listed t).mp ht
      obtain ⟨l, lt', r, tr, unique, localSign⟩ := near_crossing (transverse t ⟨a_lt_t, tb⟩ hit)
      obtain ⟨u, hu, ut⟩ := exists_between (max_lt lt' a_lt_t)
      obtain ⟨w, tw, hw⟩ := exists_between (lt_min tr tb)
      have au : a < u := (le_max_right l a).trans_lt hu
      have lu : l < u := (le_max_left l a).trans_lt hu
      have wr : w < r := hw.trans_le (min_le_left r b)
      have wb : w < b := hw.trans_le (min_le_right r b)
      have offW : f w ≠ level := fun e => (ne_of_gt tw) (unique w ⟨lt'.trans tw, wr⟩ e)
      have sideAtU : side level (f a) = side level (f u) := by
        refine side_eq_of_no_hit isPreconnected_Icc cont.continuousOn ?_
          (left_mem_Icc.mpr au.le) (right_mem_Icc.mpr au.le)
        intro s hs h
        have a_lt_s : a < s := lt_of_le_of_ne hs.1 (fun e => ends.1 (e ▸ h))
        have sb : s < b := hs.2.trans_lt (ut.trans tb)
        have member : s ∈ hits := (listed s).mpr ⟨⟨a_lt_s, sb⟩, h⟩
        exact (not_lt_of_ge (hits.min'_le s member)) (hs.2.trans_lt ut)
      have remaining (s : ℝ) : s ∈ hits.erase t ↔ s ∈ Ioo w b ∧ f s = level := by
        constructor
        · intro hs
          obtain ⟨different, member⟩ := Finset.mem_erase.mp hs
          obtain ⟨⟨_, sb⟩, hz⟩ := (listed s).mp member
          have ts : t < s := lt_of_le_of_ne (hits.min'_le s member) different.symm
          have ws : w < s := by
            by_contra! sw
            exact different (unique s ⟨lt'.trans ts, sw.trans_lt wr⟩ hz)
          exact ⟨⟨ws, sb⟩, hz⟩
        · rintro ⟨⟨ws, sb⟩, hz⟩
          exact Finset.mem_erase.mpr ⟨ne_of_gt (tw.trans ws),
            (listed s).mpr ⟨⟨a_lt_t.trans (tw.trans ws), sb⟩, hz⟩⟩
      have rest := ih (hits.erase t) (Finset.erase_ssubset ht) wb.le ⟨offW, ends.2⟩
        (fun s hs => transverse s ⟨a_lt_t.trans (tw.trans hs.1), hs.2⟩) remaining
      rw [← Finset.sum_erase_add hits (sign f level) ht, rest, localSign u ⟨lu, ut⟩ w ⟨tw, wr⟩]
      simp only [index, sideAtU]
      omega
    · have noHit : ∀ s ∈ Icc a b, f s ≠ level := by
        intro s hs h
        have a_lt_s : a < s := lt_of_le_of_ne hs.1 (fun e => ends.1 (e ▸ h))
        have sb : s < b := lt_of_le_of_ne hs.2 (fun e => ends.2 (e ▸ h))
        exact nonempty ⟨s, (listed s).mpr ⟨⟨a_lt_s, sb⟩, h⟩⟩
      rw [Finset.not_nonempty_iff_eq_empty.mp nonempty, Finset.sum_empty, index,
        side_eq_of_no_hit isPreconnected_Icc cont.continuousOn noHit
          (left_mem_Icc.mpr ab) (right_mem_Icc.mpr ab), sub_self]

theorem exists_signed_count_eq_index {f : ℝ → ℝ} {level a b : ℝ} (ab : a ≤ b)
    (cont : Continuous f) (ends : f a ≠ level ∧ f b ≠ level)
    (transverse : ∀ t ∈ Ioo a b, f t = level → TransverseAt f level t) :
    ∃ hits : Finset ℝ, (∀ t, t ∈ hits ↔ t ∈ Ioo a b ∧ f t = level) ∧
      (∑ t ∈ hits, sign f level t) = index f level a b := by
  classical
  let finite := finite_hits cont ends transverse
  have listed : ∀ t, t ∈ finite.toFinset ↔ t ∈ Ioo a b ∧ f t = level :=
    fun t => finite.mem_toFinset
  exact ⟨_, listed, sum_sign_eq_index _ ab cont ends transverse listed⟩

/-- For a transverse periodic path, choose a base point off the level and count all hits in
one period. The resulting signed count is zero. -/
theorem exists_signed_count_periodic_zero {f : ℝ → ℝ} {level period : ℝ} (pos : 0 < period)
    (cont : Continuous f) (periodic : Function.Periodic f period)
    (transverse : ∀ t, f t = level → TransverseAt f level t) :
    ∃ a : ℝ, f a ≠ level ∧
      ∃ hits : Finset ℝ, (∀ t, t ∈ hits ↔ t ∈ Ioo a (a+period) ∧ f t = level) ∧
        (∑ t ∈ hits, sign f level t) = 0 := by
  have off : ∃ a, f a ≠ level := by
    by_cases hit : f 0 = level
    · obtain ⟨l, hl, r, hr, unique, _⟩ := near_crossing (transverse 0 hit)
      obtain ⟨a, ha, ar⟩ := exists_between hr
      exact ⟨a, fun h => (ne_of_gt ha) (unique a ⟨hl.trans ha, ar⟩ h)⟩
    · exact ⟨0, hit⟩
  obtain ⟨a, ha⟩ := off
  have lr : a ≤ a+period := by linarith
  obtain ⟨hits, listed, count⟩ :=
    exists_signed_count_eq_index lr cont ⟨ha, fun e => ha ((periodic a).symm.trans e)⟩
      (fun t _ => transverse t)
  exact ⟨a, ha, hits, listed, by simpa [index, periodic a] using count⟩

end

end WellNestedWordProblem.Geometry.LevelCrossing

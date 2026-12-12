import Edt0lWordProblem.MaskStage
import Edt0lWordProblem.Grid
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# From finite mask chains to a balanced limit

Different target times need not select consecutive stages. Any two stages
are comparable by inclusion, so their symmetric difference has exactly
the difference of their sizes. This controls variation uniformly in time.
-/

namespace Edt0lWordProblem

open Set Filter MeasureTheory IntervalState
open scoped Topology ENNReal symmDiff

variable {F : ℝ → ℝ} {N C D r : ℕ}

private theorem nested_separation {e f : Endpoints r}
    (he : e ∈ admissible r) (hf : f ∈ admissible r)
    (sub : region e ⊆ region f) :
    separation e f = content id f - content id e := by
  have fin : volume (region f) ≠ ∞ := measure_ne_top_of_subset (region_subset hf) (by simp)
  rw [separation_eq_symmDiff he hf, symmDiff_of_le sub,
    measureReal_sdiff sub (measurableSet_region e) fin, content_id_eq_volume hf,
    content_id_eq_volume he]

private theorem grid_mono {s t : Finset ℕ} (le : s ⊆ t) : grid N s ⊆ grid N t := by
  intro x h
  simp only [grid, mem_iUnion] at h ⊢
  obtain ⟨i,hi,hx⟩ := h
  exact ⟨i,le hi,hx⟩

private theorem Masks.approx (m : Masks (sampledWord F N) C D r)
    (hN : 0 < N) (hF : Monotone F) (hL : LipschitzWith 1 F) :
    ∃ a : ℝ → Endpoints r,
      (∀ t ∈ Icc 0 1, a t ∈ admissible r) ∧
      (∀ t ∈ Icc 0 1, |content F (a t) - t/2| ≤ (2 * (r:ℝ) + C + D) / N) ∧
      (∀ s t, s ∈ Icc 0 1 → t ∈ Icc 0 1 →
        separation (a s) (a t) ≤ |s-t| + (2 * (r:ℝ) + C + D) / N) := by
  classical
  have stage : ∀ t : ℝ, ∃ e : Endpoints r, t ∈ Icc 0 1 →
      e ∈ admissible r ∧ (∃ k, region e = grid N (m.seen k)) ∧
      t ≤ content id e ∧ content id e ≤ t + D / (N:ℝ) ∧
      |content F e - t/2| ≤ (2 * (r:ℝ) + C + D) / N := by
    intro t
    by_cases ht : t ∈ Icc (0:ℝ) 1
    · obtain ⟨k,lo,hi⟩ := m.near_card hN ht
      obtain ⟨v,len,bd,pair,eq⟩ := m.intervals k
      rw [sampledWord_length] at bd
      have cells : cellsInIntervals v = m.seen k :=
        Finset.ext fun i => (mem_cellsInIntervals v i).trans (eq i).symm
      obtain ⟨e,he,reg,size,err⟩ := grid_approx hF hL hN len bd pair
      rw [cells] at reg size err
      refine ⟨e,fun _ => ⟨he,⟨k,reg⟩,size.symm ▸ lo,size.symm ▸ hi,?_⟩⟩
      exact Masks.fraction_estimate (by positivity) (by positivity) (by positivity)
        lo hi (m.fraction_balance hN k) err
    · exact ⟨0,fun bad => (ht bad).elim⟩
  choose a ha using stage
  refine ⟨a,fun t ht => (ha t ht).1,fun t ht => (ha t ht).2.2.2.2,?_⟩
  intro s t hs ht
  obtain ⟨es,⟨i,ei⟩,ls,us,_⟩ := ha s hs
  obtain ⟨et,⟨j,ej⟩,lt,ut,_⟩ := ha t ht
  have err : D / (N:ℝ) ≤ (2 * (r:ℝ) + C + D) / N :=
    div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)
  rcases le_total i j with le|le
  · have sub : region (a s) ⊆ region (a t) := by rw [ei,ej]; exact grid_mono (m.mono le)
    rw [nested_separation es et sub]
    linarith [neg_le_abs (s-t)]
  · have sub : region (a t) ⊆ region (a s) := by rw [ei,ej]; exact grid_mono (m.mono le)
    have flip : separation (a s) (a t) = separation (a t) (a s) := by
      rw [separation_eq_symmDiff es et, separation_eq_symmDiff et es, symmDiff_comm]
    rw [flip,nested_separation et es sub]
    linarith [le_abs_self (s-t)]

/-- Uniformly bounded masks force a family of interval states whose
cumulative mass is exactly half of the target time. -/
theorem Masked.exists_admissible_endpoints (m : Masked) (hF : Monotone F) (hL : LipschitzWith 1 F)
    (h₀ : F 0 = 0) (h₁ : F 1 = 1/2) :
    ∃ r : ℕ, ∃ a : ℝ → Endpoints r, (∀ t ∈ Icc 0 1, a t ∈ admissible r) ∧
      (∀ t ∈ Icc 0 1, content F (a t) = t/2) ∧
      (∀ s ∈ Icc 0 1, ∀ t ∈ Icc 0 1, separation (a s) (a t) ≤ |s-t|) := by
  classical
  obtain ⟨C,D,r,m⟩ := m
  let N := fun n : ℕ => 2 * (n+1)
  have step (n : ℕ) := (m _ (sampledWord_balanced hF hL h₀ h₁ (n+1))).some.approx
    (by omega) hF hL
  choose a ha hb hc using step
  have hN : Tendsto N atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b] with n hn
    dsimp [N]
    omega
  have δ := (tendsto_const_div_atTop_nhds_zero_nat (2 * (r:ℝ) + C + D)).comp hN
  exact ⟨r,balanced_limit hL.continuous a ha _ δ hb hc⟩

end Edt0lWordProblem

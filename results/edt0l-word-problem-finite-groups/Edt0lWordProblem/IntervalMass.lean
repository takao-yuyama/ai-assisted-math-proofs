import Edt0lWordProblem.IntervalStates

namespace Edt0lWordProblem.IntervalState

open Set Filter MeasureTheory Function
open scoped Topology ENNReal symmDiff

/-- Measure the intervals using a cumulative distribution function. -/
def content (F : ℝ → ℝ) (e : Endpoints r) : ℝ :=
  ∑ i, (F (e i).2 - F (e i).1)

private def overlap (e f : Endpoints r) : ℝ :=
  ∑ ij : Fin r × Fin r, max (min (e ij.1).2 (f ij.2).2 - max (e ij.1).1 (f ij.2).1) 0

def separation (e f : Endpoints r) : ℝ := content id e + content id f - 2 * overlap e f

theorem continuous_content (F : ℝ → ℝ) (hF : Continuous F) :
    Continuous (content F (r := r)) := by
  unfold content
  fun_prop

theorem continuous_separation : Continuous (fun p : Endpoints r × Endpoints r =>
    separation p.1 p.2) := by
  unfold separation overlap content
  fun_prop

private theorem pairwise_disjoint_Ioc {e : Endpoints r} (h : e ∈ admissible r) :
    Pairwise (Disjoint on fun i => Ioc (e i).1 (e i).2) := by
  intro i j hne
  have one {i j : Fin r} (hij : i < j) : Disjoint (Ioc (e i).1 (e i).2) (Ioc (e j).1 (e j).2) := by
    refine Set.disjoint_left.mpr (fun x hx hy => ?_)
    exact (not_lt_of_ge (hx.2.trans (h.2 i j hij))) hy.1
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact one hlt
  · exact (one hlt).symm

private theorem volume_real_iUnion_fintype {ι : Type} [Fintype ι] {s : ι → Set ℝ}
    (hd : Pairwise (Disjoint on s)) (hm : ∀ i, MeasurableSet (s i))
    (hf : ∀ i, volume (s i) ≠ ∞) :
    volume.real (⋃ i, s i) = ∑ i, volume.real (s i) := by
  have eq : (⋃ i ∈ (Finset.univ : Finset ι), s i) = ⋃ i, s i := by ext x; simp
  simpa only [eq] using
    (measureReal_biUnion_finset (μ := volume) (s := Finset.univ)
      (fun _ _ _ _ h => hd h) (fun i _ => hm i) (fun i _ => hf i))

theorem content_eq_inter_volume {K : Set ℝ} (hK : MeasurableSet K)
    {F : ℝ → ℝ} (hF : ∀ a b, a ≤ b → F b - F a = volume.real (Ioc a b ∩ K))
    {e : Endpoints r} (he : e ∈ admissible r) :
    content F e = volume.real (region e ∩ K) := by
  unfold content region
  rw [Set.iUnion_inter]
  rw [volume_real_iUnion_fintype (fun i j h => (pairwise_disjoint_Ioc he h).mono inter_subset_left
      inter_subset_left) (fun _ => measurableSet_Ioc.inter hK)
      (fun i => measure_ne_top_of_subset inter_subset_left (by simp))]
  exact Finset.sum_congr rfl (fun i _ => hF _ _ (he.1 i).2.1)

theorem content_id_eq_volume {e : Endpoints r} (he : e ∈ admissible r) :
    content id e = volume.real (region e) := by
  have hF (a b : ℝ) (h : a ≤ b) :
      b - a = volume.real (Ioc a b ∩ (univ : Set ℝ)) := by
    simp [Real.volume_real_Ioc_of_le h]
  have h := content_eq_inter_volume (F := id) MeasurableSet.univ hF he
  rwa [Set.inter_univ] at h

private theorem overlap_eq_volume {e f : Endpoints r} (he : e ∈ admissible r)
    (hf : f ∈ admissible r) :
    overlap e f = volume.real (region e ∩ region f) := by
  let sets (ij : Fin r × Fin r) := Ioc (e ij.1).1 (e ij.1).2 ∩ Ioc (f ij.2).1 (f ij.2).2
  have hset : region e ∩ region f = ⋃ ij, sets ij := by
    ext x
    simp only [sets, region, mem_inter_iff, mem_iUnion, Prod.exists]
    aesop
  have hd : Pairwise (Disjoint on sets) := by
    intro i j hij
    by_cases hi : i.1 = j.1
    · exact (pairwise_disjoint_Ioc hf (by intro eq; exact hij (Prod.ext hi eq))).mono
        inter_subset_right inter_subset_right
    · exact (pairwise_disjoint_Ioc he hi).mono inter_subset_left inter_subset_left
  rw [hset, volume_real_iUnion_fintype hd (fun _ => measurableSet_Ioc.inter measurableSet_Ioc)
    (fun _ => measure_ne_top_of_subset inter_subset_left (by simp))]
  apply Finset.sum_congr rfl
  intro i _
  rw [show sets i = Ioc (max (e i.1).1 (f i.2).1) (min (e i.1).2 (f i.2).2) from
      Set.Ioc_inter_Ioc, Real.volume_real_Ioc]

theorem separation_eq_symmDiff {e f : Endpoints r} (he : e ∈ admissible r)
    (hf : f ∈ admissible r) :
    separation e f = volume.real (region e ∆ region f) := by
  have me : volume (region e) ≠ ∞ :=
    measure_ne_top_of_subset (region_subset he) (by simp)
  have mf : volume (region f) ≠ ∞ :=
    measure_ne_top_of_subset (region_subset hf) (by simp)
  rw [separation, content_id_eq_volume he, content_id_eq_volume hf, overlap_eq_volume he hf,
    measureReal_symmDiff_eq (measurableSet_region _) (measurableSet_region _) me mf]
  have h1 := measureReal_inter_add_sdiff (s := region e) (μ := volume) (measurableSet_region f) me
  have h2 := measureReal_inter_add_sdiff (s := region f) (μ := volume) (measurableSet_region e) mf
  rw [Set.inter_comm] at h2
  linarith

/-- Limits of approximate sweeps preserve their measured size, colour balance and variation bound. -/
theorem balanced_limit {F : ℝ → ℝ} (hF : Continuous F)
    (e : ℕ → ℝ → Endpoints r)
    (he : ∀ n t, t ∈ Icc 0 1 → e n t ∈ admissible r)
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (hc : ∀ n t, t ∈ Icc 0 1 → |content F (e n t) - t/2| ≤ δ n)
    (hd : ∀ n s t, s ∈ Icc 0 1 → t ∈ Icc 0 1 →
      separation (e n s) (e n t) ≤ |s-t| + δ n) :
    ∃ a : ℝ → Endpoints r, (∀ t ∈ Icc 0 1, a t ∈ admissible r) ∧
      (∀ t ∈ Icc 0 1, content F (a t) = t/2) ∧
      (∀ s ∈ Icc 0 1, ∀ t ∈ Icc 0 1, separation (a s) (a t) ≤ |s-t|) := by
  classical
  let u : Ultrafilter ℕ := Ultrafilter.of atTop
  have hu : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have h (t : ℝ) : ∃ a : Endpoints r, t ∈ Icc 0 1 →
      a ∈ admissible r ∧ Tendsto (fun n => e n t) u (𝓝 a) := by
    by_cases ht : t ∈ Icc 0 1
    · have hm : admissible r ∈ u.map (fun n => e n t) := by
        change admissible r ∈ Filter.map (fun n => e n t) (u : Filter ℕ)
        rw [Filter.mem_map]
        exact Filter.Eventually.of_forall (fun n => he n t ht)
      obtain ⟨a, ha, hlim⟩ := (isCompact_admissible r).ultrafilter_le_nhds' _ hm
      exact ⟨a, fun _ => ⟨ha, hlim⟩⟩
    · exact ⟨0, fun h => False.elim (ht h)⟩
  choose a ha using h
  have hδu := hδ.mono_left hu
  refine ⟨a, fun t ht => (ha t ht).1, ?_, ?_⟩
  · intro t ht
    have htend := ((continuous_content F hF).continuousAt.tendsto.comp (ha t ht).2).sub
      (tendsto_const_nhds (x := t/2))
    have hle := le_of_tendsto_of_tendsto htend.abs hδu (Filter.Eventually.of_forall
      (fun n => hc n t ht))
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)))
  · intro s hs t ht
    have hs' := ((continuous_separation (r := r)).continuousAt.tendsto.comp
      ((ha s hs).2.prodMk_nhds (ha t ht).2))
    have hbound := (tendsto_const_nhds (x := |s-t|)).add hδu
    simpa only [add_zero] using le_of_tendsto_of_tendsto hs' hbound
      (Filter.Eventually.of_forall fun n => hd n s t hs ht)

end Edt0lWordProblem.IntervalState

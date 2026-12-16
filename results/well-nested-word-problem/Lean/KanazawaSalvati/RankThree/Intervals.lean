import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-!
Finite unions of half-open intervals. A half-open convention lets inclusions
hold literally even through a limit. Charges give an additive displacement
for every curve, with cancellation at adjacent endpoints.
-/

namespace WellNestedWordProblem.MCFG.RankThree

open Set MeasureTheory BigOperators
open scoped Topology

attribute [local instance] Classical.propDecidable

abbrev Span := ℝ × ℝ

namespace Span

def carrier (p : Span) : Set ℝ := Ico p.1 p.2

def length (p : Span) : ℝ := p.2 - p.1

def Valid (p : Span) : Prop := p.1 ≤ p.2

def clip (p q : Span) : Span :=
  (max p.1 q.1, max (max p.1 q.1) (min p.2 q.2))

theorem valid_clip (p q : Span) : (p.clip q).Valid := le_max_left _ _

@[simp] theorem carrier_clip (p q : Span) :
    (p.clip q).carrier = p.carrier ∩ q.carrier := by
  ext x
  simp only [carrier, clip, mem_inter_iff, mem_Ico, max_le_iff]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, hx⟩
    rcases lt_max_iff.mp hx with h | h
    · exact False.elim ((not_lt_of_ge (max_le h₁ h₂)) h)
    · exact ⟨⟨h₁, (lt_min_iff.mp h).1⟩, h₂, (lt_min_iff.mp h).2⟩
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    exact ⟨⟨h₁, h₃⟩, lt_max_of_lt_right (lt_min h₂ h₄)⟩

theorem length_nonneg {p : Span} (hp : p.Valid) : 0 ≤ p.length := sub_nonneg.mpr hp

end Span

variable {ι κ : Type*}

def cover (I : ι → Span) : Set ℝ := ⋃ i, (I i).carrier

@[simp] theorem mem_cover (I : ι → Span) (x : ℝ) :
    x ∈ cover I ↔ ∃ i, x ∈ (I i).carrier := Set.mem_iUnion

def DisjointSpans (I : ι → Span) : Prop :=
  Pairwise (fun i j => Disjoint (I i).carrier (I j).carrier)

theorem disjoint_of_order {p q : Span} (h : p.2 ≤ q.1) :
    Disjoint p.carrier q.carrier := by
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  exact (not_lt_of_ge (h.trans hy.1)) hx.2

def mass [Fintype ι] (I : ι → Span) : ℝ := ∑ i, (I i).length

def displacement {E : Type*} [AddCommGroup E] [Fintype ι]
    (f : ℝ → E) (I : ι → Span) : E := ∑ i, (f (I i).2 - f (I i).1)

private noncomputable def endpoints [Fintype ι] (I : ι → Span) : ℝ →₀ ℤ :=
  ∑ i, (Finsupp.single (I i).2 1 - Finsupp.single (I i).1 1)

private noncomputable def evaluate {E : Type*} [AddCommGroup E]
    (f : ℝ → E) : (ℝ →₀ ℤ) →+ E :=
  Finsupp.liftAddHom (fun t => zmultiplesHom E (f t))

private theorem evaluate_endpoints {E : Type*} [AddCommGroup E] [Fintype ι]
    (f : ℝ → E) (I : ι → Span) :
    evaluate f (endpoints I) = displacement f I := by
  classical
  simp only [endpoints, displacement, map_sum, map_sub, evaluate,
    Finsupp.liftAddHom_apply_single, zmultiplesHom, Equiv.coe_fn_mk, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk, one_zsmul]

private theorem endpoints_at (x : ℝ) [Fintype ι] (I : ι → Span)
    (hv : ∀ i, (I i).Valid) :
    evaluate (fun t => if t ≤ x then (1 : ℤ) else 0) (endpoints I) =
      -(∑ i, if x ∈ (I i).carrier then (1 : ℤ) else 0) := by
  classical
  rw [evaluate_endpoints, displacement, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h := hv i
  simp only [Span.carrier, mem_Ico]
  unfold Span.Valid at h
  by_cases h₁ : (I i).1 ≤ x <;> by_cases h₂ : (I i).2 ≤ x
  · simp [h₁, h₂, not_lt_of_ge h₂]
  · simp [h₁, h₂, lt_of_not_ge h₂]
  · exact False.elim (h₁ (h.trans h₂))
  · simp [h₁, h₂]

private theorem endpoints_ext {p q : ℝ →₀ ℤ}
    (h : ∀ x, evaluate (fun t => if t ≤ x then (1 : ℤ) else 0) p =
      evaluate (fun t => if t ≤ x then (1 : ℤ) else 0) q) : p = q := by
  classical
  by_contra hne
  let m := p - q
  have hn : m.support.Nonempty := Finsupp.support_nonempty_iff.mpr (sub_ne_zero.mpr hne)
  let x := m.support.min' hn
  have hx : x ∈ m.support := Finset.min'_mem _ _
  have he : evaluate (fun t => if t ≤ x then (1 : ℤ) else 0) m = 0 := by
    simp [m, h x]
  have hf : evaluate (fun t => if t ≤ x then (1 : ℤ) else 0) m = m x := by
    rw [evaluate, Finsupp.liftAddHom_apply, Finsupp.sum, Finset.sum_eq_single x]
    · simp [zmultiplesHom]
    · intro t ht hne'
      have hle : x ≤ t := Finset.min'_le _ _ ht
      have hlt : x < t := lt_of_le_of_ne hle (Ne.symm hne')
      simp [not_le_of_gt hlt, zmultiplesHom]
    · intro h
      exact False.elim (h hx)
  exact (Finsupp.mem_support_iff.mp hx) (hf ▸ he)

private theorem cover_count [Fintype ι] (I : ι → Span) (hd : DisjointSpans I)
    (x : ℝ) :
    (∑ i, if x ∈ (I i).carrier then (1 : ℤ) else 0) = if x ∈ cover I then 1 else 0 := by
  classical
  by_cases hx : x ∈ cover I
  · obtain ⟨i, hi⟩ := (mem_cover I x).mp hx
    rw [ite_eq_left hx, Finset.sum_eq_single i]
    · simp [hi]
    · intro j _ hj
      exact ite_eq_right (fun hmem => Set.disjoint_left.mp (hd hj) hmem hi)
    · simp
  · rw [ite_eq_right hx]
    apply Finset.sum_eq_zero
    intro i _
    exact ite_eq_right (fun hi => hx ((mem_cover I x).mpr ⟨i, hi⟩))

theorem displacement_ext {E : Type*} [AddCommGroup E] [Fintype ι] [Fintype κ]
    (f : ℝ → E) {I : ι → Span} {J : κ → Span}
    (hi : ∀ i, (I i).Valid) (hj : ∀ j, (J j).Valid)
    (hdi : DisjointSpans I) (hdj : DisjointSpans J) (he : cover I = cover J) :
    displacement f I = displacement f J := by
  have h : endpoints I = endpoints J := by
    apply endpoints_ext
    intro x
    rw [endpoints_at x I hi, endpoints_at x J hj, cover_count I hdi, cover_count J hdj, he]
  rw [← evaluate_endpoints, ← evaluate_endpoints, h]

theorem measurableSet_cover [Fintype ι] (I : ι → Span) : MeasurableSet (cover I) :=
  MeasurableSet.iUnion fun _ => measurableSet_Ico

theorem volume_cover [Fintype ι] (I : ι → Span) (hv : ∀ i, (I i).Valid)
    (hd : DisjointSpans I) : volume (cover I) = ENNReal.ofReal (mass I) := by
  rw [cover, measure_iUnion hd (fun _ => measurableSet_Ico), tsum_fintype, mass]
  simp only [Span.carrier, Real.volume_Ico, Span.length]
  symm
  exact ENNReal.ofReal_sum_of_nonneg fun i _ => Span.length_nonneg (hv i)

theorem volumeReal_cover [Fintype ι] (I : ι → Span) (hv : ∀ i, (I i).Valid)
    (hd : DisjointSpans I) : volume.real (cover I) = mass I := by
  rw [measureReal_def, volume_cover I hv hd, ENNReal.toReal_ofReal]
  exact Finset.sum_nonneg fun i _ => Span.length_nonneg (hv i)

theorem mass_mono [Fintype ι] [Fintype κ] {I : ι → Span} {J : κ → Span}
    (hi : ∀ i, (I i).Valid) (hj : ∀ j, (J j).Valid)
    (hdi : DisjointSpans I) (hdj : DisjointSpans J) (h : cover I ⊆ cover J) :
    mass I ≤ mass J := by
  rw [← volumeReal_cover I hi hdi, ← volumeReal_cover J hj hdj]
  exact measureReal_mono h (by rw [volume_cover J hj hdj]; exact ENNReal.ofReal_ne_top)

def cross (I : ι → Span) (J : κ → Span) (ij : ι × κ) : Span := (I ij.1).clip (J ij.2)

@[simp] theorem cover_cross (I : ι → Span) (J : κ → Span) :
    cover (cross I J) = cover I ∩ cover J := by
  ext x
  simp only [mem_cover, mem_inter_iff, cross, Span.carrier_clip, Prod.exists]
  constructor
  · rintro ⟨i, j, hi, hj⟩
    exact ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    exact ⟨i, j, hi, hj⟩

theorem disjoint_cross {I : ι → Span} {J : κ → Span} (hi : DisjointSpans I)
    (hj : DisjointSpans J) : DisjointSpans (cross I J) := by
  rintro ⟨i,j⟩ ⟨i',j'⟩ h
  rw [cross, cross, Span.carrier_clip, Span.carrier_clip]
  by_cases he : i = i'
  · have hn : j ≠ j' := fun h' => h (Prod.ext he h')
    exact (hj hn).mono inter_subset_right inter_subset_right
  · exact (hi he).mono inter_subset_left inter_subset_left

theorem contains_right_neighborhood [Finite ι] (I : ι → Span) (x : ℝ) :
    ∃ b > x, ∀ y ∈ Ico x b, (y ∈ cover I ↔ x ∈ cover I) := by
  classical
  let := Fintype.ofFinite ι
  let pts := (Finset.univ.image (fun i => (I i).1) ∪
    Finset.univ.image (fun i => (I i).2)).filter (x < ·)
  obtain ⟨b, hb, hbound⟩ : ∃ b > x, ∀ t ∈ pts, b ≤ t := by
    by_cases h : pts.Nonempty
    · refine ⟨pts.min' h, ?_, fun t ht => Finset.min'_le _ _ ht⟩
      exact (Finset.mem_filter.mp (Finset.min'_mem _ _)).2
    · refine ⟨x + 1, by linarith, fun t ht => ?_⟩
      exact False.elim (h ⟨t, ht⟩)
  have hpt : ∀ i, (x < (I i).1 → b ≤ (I i).1) ∧ (x < (I i).2 → b ≤ (I i).2) := by
    intro i
    constructor <;> intro h <;> apply hbound <;> simp [pts, h]
  refine ⟨b, hb, fun y hy => ?_⟩
  have heq (i : ι) : y ∈ (I i).carrier ↔ x ∈ (I i).carrier := by
    have hh := hpt i
    change (I i).1 ≤ y ∧ y < (I i).2 ↔ (I i).1 ≤ x ∧ x < (I i).2
    constructor
    · rintro ⟨ha, hc⟩
      exact ⟨le_of_not_gt (fun h => (not_le_of_gt (lt_of_lt_of_le hy.2 (hh.1 h))) ha),
        hy.1.trans_lt hc⟩
    · rintro ⟨ha, hc⟩
      exact ⟨ha.trans hy.1, hy.2.trans_le (hh.2 hc)⟩
  simp only [mem_cover, heq]

theorem subset_of_equal_inter_mass [Fintype ι] [Fintype κ]
    {I : ι → Span} {J : κ → Span} (hvi : ∀ i, (I i).Valid)
    (hdi : DisjointSpans I) (hdj : DisjointSpans J)
    (he : mass (cross I J) = mass I) : cover I ⊆ cover J := by
  classical
  intro x hxi
  by_contra hxj
  obtain ⟨u, hu, hi⟩ := contains_right_neighborhood I x
  obtain ⟨v, hv, hj⟩ := contains_right_neighborhood J x
  have hb : x < min u v := lt_min hu hv
  have hs : Ico x (min u v) ⊆ cover I \ cover J := by
    intro y hy
    exact ⟨(hi y ⟨hy.1, hy.2.trans_le (min_le_left _ _)⟩).mpr hxi,
      fun h => hxj ((hj y ⟨hy.1, hy.2.trans_le (min_le_right _ _)⟩).mp h)⟩
  have H := measure_mono (μ := volume) hs
  have hf : volume (cover I) ≠ ⊤ := by rw [volume_cover I hvi hdi]; exact ENNReal.ofReal_ne_top
  have hint : volume (cover I ∩ cover J) = volume (cover I) := by
    rw [← cover_cross, volume_cover (cross I J) (fun _ => Span.valid_clip _ _) (disjoint_cross hdi hdj),
      he, volume_cover I hvi hdi]
  have hz : volume (cover I \ cover J) = 0 := by
    rw [← Set.sdiff_inter_self_eq_sdiff]
    rw [measure_sdiff inter_subset_right ((measurableSet_cover J).inter (measurableSet_cover I)).nullMeasurableSet]
    · rw [Set.inter_comm (cover J), hint, tsub_self]
    · rwa [Set.inter_comm (cover J), hint]
  rw [hz, Real.volume_Ico] at H
  exact (not_le_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr hb))) H

theorem mass_cross_eq_iff [Fintype ι] [Fintype κ] {I : ι → Span} {J : κ → Span}
    (hvi : ∀ i, (I i).Valid) (hdi : DisjointSpans I) (hdj : DisjointSpans J) :
    mass (cross I J) = mass I ↔ cover I ⊆ cover J := by
  refine ⟨subset_of_equal_inter_mass hvi hdi hdj, fun h => ?_⟩
  rw [← volumeReal_cover (cross I J) (fun _ => Span.valid_clip _ _) (disjoint_cross hdi hdj),
    ← volumeReal_cover I hvi hdi, cover_cross, Set.inter_eq_left.mpr h]

end WellNestedWordProblem.MCFG.RankThree

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic

namespace Edt0lWordProblem

open Set Filter MeasureTheory
open scoped Topology ENNReal symmDiff

/-- A subset of the unit interval presented by a bounded number of ordered intervals. -/
def IntervalState (r : ℕ) (s : Set ℝ) : Prop :=
  ∃ l : List (ℝ × ℝ), l.length ≤ r ∧
    (∀ e ∈ l, 0 ≤ e.1 ∧ e.1 ≤ e.2 ∧ e.2 ≤ 1) ∧
    l.Pairwise (fun e f => e.2 ≤ f.1) ∧ s = ⋃ e ∈ l, Ioc e.1 e.2

namespace IntervalState

abbrev Endpoints (r : ℕ) := Fin r → ℝ × ℝ

def admissible (r : ℕ) : Set (Endpoints r) :=
  {e | (∀ i, 0 ≤ (e i).1 ∧ (e i).1 ≤ (e i).2 ∧ (e i).2 ≤ 1) ∧
    ∀ i j, i < j → (e i).2 ≤ (e j).1}

def region (e : Endpoints r) : Set ℝ := ⋃ i, Ioc (e i).1 (e i).2

theorem isCompact_admissible (r : ℕ) : IsCompact (admissible r) := by
  let h : Set (Endpoints r) := {e | (∀ i, (e i).1 ≤ (e i).2) ∧
    ∀ i j, i < j → (e i).2 ≤ (e j).1}
  have eq : admissible r = Icc 0 1 ∩ h := by
    ext e
    change ((∀ i, 0 ≤ (e i).1 ∧ (e i).1 ≤ (e i).2 ∧ (e i).2 ≤ 1) ∧ _) ↔ _
    rw [mem_inter_iff, mem_Icc]
    change _ ↔ ((∀ i, 0 ≤ (e i).1 ∧ 0 ≤ (e i).2) ∧
      (∀ i, (e i).1 ≤ 1 ∧ (e i).2 ≤ 1)) ∧ _
    constructor
    · rintro ⟨hb, ho⟩
      exact ⟨⟨fun i => ⟨(hb i).1, (hb i).1.trans (hb i).2.1⟩,
        fun i => ⟨(hb i).2.1.trans (hb i).2.2, (hb i).2.2⟩⟩,
        fun i => (hb i).2.1, ho⟩
    · rintro ⟨⟨hl, hu⟩, hb, ho⟩
      exact ⟨fun i => ⟨(hl i).1, hb i, (hu i).2⟩, ho⟩
  rw [eq]
  apply isCompact_Icc.inter_right
  have he : h = (⋂ i, {e : Endpoints r | (e i).1 ≤ (e i).2}) ∩
      ⋂ i, ⋂ j, ⋂ (_ : i < j), {e : Endpoints r | (e i).2 ≤ (e j).1} := by
    ext e
    simp [h]
  rw [he]
  exact (isClosed_iInter fun i => isClosed_le ((continuous_apply i).fst)
    ((continuous_apply i).snd)).inter
    (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le ((continuous_apply i).snd) ((continuous_apply j).fst))

theorem measurableSet_region (e : Endpoints r) : MeasurableSet (region e) :=
  MeasurableSet.iUnion fun _ => measurableSet_Ioc

theorem region_subset {e : Endpoints r} (h : e ∈ admissible r) : region e ⊆ Ioc 0 1 := by
  rintro z hz
  obtain ⟨i, hi⟩ := mem_iUnion.mp hz
  exact ⟨(h.1 i).1.trans_lt hi.1, hi.2.trans (h.1 i).2.2⟩

theorem of_region {e : Endpoints r} (h : e ∈ admissible r) : IntervalState r (region e) := by
  refine ⟨List.ofFn e, by simp, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact h.1 i
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_ofFn]
    exact h.2 ⟨i, by simpa using hi⟩ ⟨j, by simpa using hj⟩ hij
  · ext x
    simp [region, List.mem_ofFn]

theorem exists_endpoints {s : Set ℝ} (h : IntervalState r s) :
    ∃ e ∈ admissible r, region e = s := by
  obtain ⟨l, hl, hb, ho, rfl⟩ := h
  let e : Endpoints r := fun i => l[i.val]?.getD (1,1)
  have hmem (i : Fin r) (hi : i.val < l.length) : e i ∈ l := by
    simp [e, List.getElem?_eq_getElem hi]
  refine ⟨e, ⟨?_, ?_⟩, ?_⟩
  · intro i
    by_cases hi : i.val < l.length
    · exact hb _ (hmem i hi)
    · simp [e, List.getElem?_eq_none (by omega : l.length ≤ i.val)]
  · intro i j hij
    have hj : j.val < l.length ∨ l.length ≤ j.val := lt_or_ge _ _
    rcases hj with hj | hj
    · have hi : i.val < l.length := (show i.val < j.val from hij).trans hj
      simpa [e, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] using
        (List.pairwise_iff_getElem.mp ho) i.val j.val hi hj hij
    · have h : (e i).2 ≤ 1 := by
        by_cases hi : i.val < l.length
        · exact (hb _ (hmem i hi)).2.2
        · simp [e, List.getElem?_eq_none (by omega : l.length ≤ i.val)]
      simpa only [e, List.getElem?_eq_none hj, Option.getD_none] using h
  · ext x
    simp only [region, Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      by_cases h : i.val < l.length
      · exact ⟨e i, hmem i h, hi⟩
      · simp [e, List.getElem?_eq_none (by omega : l.length ≤ i.val)] at hi
    · rintro ⟨a, ha, hx⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
      exact ⟨⟨i, hi.trans_le hl⟩, by simpa [e, List.getElem?_eq_getElem hi] using hx⟩

end IntervalState
end Edt0lWordProblem

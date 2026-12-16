import WNOrientedLevelCrossings
import Mathlib.Topology.Order.Compact

/-! Intersection index for maps whose set of level hits is compact, including
invariance under a homotopy with a compact set of hits. -/

namespace WellNestedWordProblem.Geometry.LevelCrossing

open Set
open scoped BigOperators

noncomputable section

/-- At far enough endpoints, the signs of the two sides give a fixed intersection index. -/
def StableIndex (f : ℝ → ℝ) (level : ℝ) (n : ℤ) : Prop :=
  ∃ a b : ℝ, a ≤ b ∧ ∀ l ≤ a, ∀ r ≥ b,
    f l ≠ level ∧ f r ≠ level ∧ index f level l r = n

theorem StableIndex.unique {f : ℝ → ℝ} {level : ℝ} {n m : ℤ}
    (hn : StableIndex f level n) (hm : StableIndex f level m) : n = m := by
  obtain ⟨a, b, _, one⟩ := hn
  obtain ⟨c, d, _, two⟩ := hm
  exact (one (min a c) (min_le_left _ _) (max b d) (le_max_left _ _)).2.2.symm.trans
    (two (min a c) (min_le_right _ _) (max b d) (le_max_right _ _)).2.2

theorem stableIndex_of_avoids {f : ℝ → ℝ} {level a b : ℝ} (cont : Continuous f)
    (ab : a ≤ b) (outsideLeft : ∀ l ≤ a, f l ≠ level) (outsideRight : ∀ r ≥ b, f r ≠ level) :
    StableIndex f level (index f level a b) := by
  refine ⟨a, b, ab, fun l la r br => ⟨outsideLeft l la, outsideRight r br, ?_⟩⟩
  have left : side level (f l) = side level (f a) :=
    side_eq_of_no_hit isPreconnected_Icc cont.continuousOn (fun x hx => outsideLeft x hx.2)
      (left_mem_Icc.mpr la) (right_mem_Icc.mpr la)
  have right : side level (f b) = side level (f r) :=
    side_eq_of_no_hit isPreconnected_Icc cont.continuousOn (fun x hx => outsideRight x hx.1)
      (left_mem_Icc.mpr br) (right_mem_Icc.mpr br)
  simp only [index, left, right]

private theorem avoids_tails_of_isCompact {R : Set ℝ} (compact : IsCompact R) :
    ∃ a b : ℝ, a ≤ b ∧ (∀ l ≤ a, l ∉ R) ∧ (∀ r ≥ b, r ∉ R) := by
  obtain ⟨L, hL⟩ := compact.bddBelow
  obtain ⟨U, hU⟩ := compact.bddAbove
  refine ⟨min L U - 1, max L U + 1, ?_, ?_, ?_⟩
  · linarith [min_le_left L U, le_max_left L U]
  · intro l hl member
    linarith [min_le_left L U, hL member]
  · intro r hr member
    linarith [le_max_right L U, hU member]

theorem existsUnique_stableIndex {f : ℝ → ℝ} {level : ℝ} (cont : Continuous f)
    (compact : IsCompact {t | f t = level}) : ∃! n, StableIndex f level n := by
  obtain ⟨a, b, ab, left, right⟩ := avoids_tails_of_isCompact compact
  have stable := stableIndex_of_avoids cont ab left right
  exact ⟨_, stable, fun _ other => other.unique stable⟩

/-- For a transverse line, the stable index is the signed sum of all geometric crossings. -/
theorem exists_signed_count_eq_stableIndex {f : ℝ → ℝ} {level : ℝ} {n : ℤ}
    (cont : Continuous f) (stable : StableIndex f level n)
    (transverse : ∀ t, f t = level → TransverseAt f level t) :
    ∃ hits : Finset ℝ, (∀ t, t ∈ hits ↔ f t = level) ∧ (∑ t ∈ hits, sign f level t) = n := by
  obtain ⟨a, b, ab, far⟩ := stable
  obtain ⟨ha, hb, equal⟩ := far a le_rfl b le_rfl
  obtain ⟨hits, listed, count⟩ :=
    exists_signed_count_eq_index ab cont ⟨ha, hb⟩ (fun t _ => transverse t)
  refine ⟨hits, fun t => (listed t).trans ⟨And.right, fun hit => ⟨⟨?_, ?_⟩, hit⟩⟩, count.trans equal⟩
  · exact lt_of_not_ge fun ht => (far t ht b le_rfl).1 hit
  · exact lt_of_not_ge fun ht => (far a le_rfl t ht).2.1 hit

/-- A family with preconnected parameter space has one common stable index if the
full level set in its parameter domain is compact. -/
theorem exists_common_stableIndex {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y]
    {F : ℝ × Y → ℝ} (cont : Continuous F) {level : ℝ}
    (compact : IsCompact {p | F p = level}) (reference : Y) :
    ∃ n, ∀ y, StableIndex (fun t => F (t,y)) level n := by
  obtain ⟨a, b, ab, left, right⟩ := avoids_tails_of_isCompact (compact.image continuous_fst)
  have leftOff (l : ℝ) (hl : l ≤ a) (y : Y) : F (l,y) ≠ level :=
    fun h => left l hl ⟨(l,y), h, rfl⟩
  have rightOff (r : ℝ) (hr : b ≤ r) (y : Y) : F (r,y) ≠ level :=
    fun h => right r hr ⟨(r,y), h, rfl⟩
  have side_fixed (t : ℝ) (off : ∀ y, F (t,y) ≠ level) (y : Y) :
      side level (F (t,y)) = side level (F (t,reference)) :=
    side_eq_of_no_hit (f := fun z : Y => F (t,z)) isPreconnected_univ
      (cont.comp (continuous_const.prodMk continuous_id)).continuousOn (fun z _ => off z)
      (mem_univ y) (mem_univ reference)
  refine ⟨index (fun t => F (t,reference)) level a b, fun y => ?_⟩
  have same : index (fun t => F (t,y)) level a b = index (fun t => F (t,reference)) level a b := by
    simp only [index, side_fixed a (leftOff a le_rfl) y, side_fixed b (rightOff b le_rfl) y]
  rw [← same]
  exact stableIndex_of_avoids (cont.comp (continuous_id.prodMk continuous_const)) ab
    (fun t ht => leftOff t ht y) (fun t ht => rightOff t ht y)

end

end WellNestedWordProblem.Geometry.LevelCrossing

import Mathlib.Data.Fintype.Card
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

/-! A uniformly wide time window for any finite set of swept circle endpoints.
All coordinates on that window can be taken in the fixed mesh interval [0,1]. -/
namespace Marsh.EndpointWindows

open Set Finset Function

/-- Among k+1 equal consecutive intervals one misses all k marks in its interior.
Marks at dividing times do not count against either adjacent interval. -/
theorem avoid_marks (a b : ℝ) (hab : a < b) (marks : Finset ℝ) :
    ∃ u v, a ≤ u ∧ v ≤ b ∧ v-u = (b-a)/(marks.card+1) ∧
      ∀ t ∈ marks, t ∉ Ioo u v := by
  classical
  let δ := (b-a)/(marks.card+1)
  have pos : 0 < δ := div_pos (sub_pos.mpr hab) (by positivity)
  let grid := fun k : ℕ => a + k*δ
  have mono : StrictMono grid := by
    intro i j h
    change a + (i:ℝ)*δ < a + (j:ℝ)*δ
    exact add_lt_add_right (mul_lt_mul_of_pos_right (show (i:ℝ) < (j:ℝ) by exact_mod_cast h) pos) _
  have last : grid (marks.card+1) = b := by
    dsimp [grid, δ]
    push_cast
    field_simp
    ring
  have empty : ∃ i : Fin (marks.card+1), ∀ t ∈ marks, t ∉ Ioo (grid i) (grid (i+1)) := by
    by_contra! h
    choose x hx hx' using h
    let f : Fin (marks.card+1) → (↑marks : Set ℝ) := fun i => ⟨x i, hx i⟩
    have inj : Injective f := by
      intro i j he
      have same : x i = x j := congrArg Subtype.val he
      have no_lt (k l : Fin (marks.card+1)) (kl : k < l) (hkl : x k = x l) : False := by
        have border := mono.monotone (show k.val+1 ≤ l.val from kl)
        have left := (hx' k).2
        have right := (hx' l).1
        rw [← hkl] at right
        linarith
      exact le_antisymm (le_of_not_gt (fun h => no_lt j i h same.symm)) (le_of_not_gt (fun h => no_lt i j h same))
    have impossible := Fintype.card_le_of_injective f inj
    simp at impossible
  obtain ⟨i,hi⟩ := empty
  refine ⟨grid i, grid (i+1), ?_, ?_, ?_, hi⟩
  · simpa [grid] using mono.monotone (Nat.zero_le i.val)
  · rw [← last]; exact mono.monotone i.isLt
  · dsimp [grid]; push_cast; ring

/-- A monotone or antitone real lift whose range is shorter than a turn needs
at most one designated crossing time. On either closed side its values fit
in one closed unit cell with an integral origin. -/
theorem one_seam {a b : ℝ} (hab : a ≤ b) (X : ℝ → ℝ) (hc : ContinuousOn X (Icc a b))
    (hm : MonotoneOn X (Icc a b) ∨ AntitoneOn X (Icc a b)) (span : |X b-X a| < 1) :
    ∃ τ ∈ Icc a b, ∀ u v, a ≤ u → u ≤ v → v ≤ b → τ ∉ Ioo u v →
      ∃ k : ℤ, ∀ t ∈ Icc u v, X t - k ∈ Icc (0:ℝ) 1 := by
  let low := min (X a) (X b)
  let high := max (X a) (X b)
  let k : ℤ := ⌊low⌋
  let seam : ℝ := (k:ℝ)+1
  have a_in : a ∈ Icc a b := ⟨le_rfl,hab⟩
  have b_in : b ∈ Icc a b := ⟨hab,le_rfl⟩
  have lo : (k:ℝ) ≤ low := Int.floor_le _
  have als : low < seam := Int.lt_floor_add_one _
  have width : high-low < 1 := by
    rcases le_total (X a) (X b) with h | h
    · simpa [low,high,min_eq_left h,max_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)] using span
    · simpa [low,high,min_eq_right h,max_eq_left h,abs_of_nonpos (sub_nonpos.mpr h),neg_sub] using span
  have bounds {t} (ht : t ∈ Icc a b) : low ≤ X t ∧ X t ≤ high := by
    rcases hm with h | h
    · exact ⟨(min_le_left ..).trans (h a_in ht ht.1), (h ht b_in ht.2).trans (le_max_right ..)⟩
    · exact ⟨(min_le_right ..).trans (h ht b_in ht.2), (h a_in ht ht.1).trans (le_max_left ..)⟩
  have cell {u v} (hu : a ≤ u) (hv : v ≤ b)
      (side : (∀ t ∈ Icc u v, X t ≤ seam) ∨ (∀ t ∈ Icc u v, seam ≤ X t)) :
      ∃ K : ℤ, ∀ t ∈ Icc u v, X t-K ∈ Icc (0:ℝ) 1 := by
    rcases side with side | side
    · refine ⟨k,fun t ht => ?_⟩
      exact ⟨sub_nonneg.mpr (lo.trans (bounds ⟨hu.trans ht.1,ht.2.trans hv⟩).1),
        by have := side t ht; dsimp [seam] at this; linarith⟩
    · refine ⟨k+1,fun t ht => ?_⟩
      have near := (bounds ⟨hu.trans ht.1,ht.2.trans hv⟩).2
      have above := side t ht
      dsimp [seam] at above als
      simp only [Int.cast_add, Int.cast_one]
      constructor <;> linarith
  by_cases cross : seam ≤ high
  · have image : seam ∈ X '' Icc a b := by
      rcases le_total (X a) (X b) with h | h
      · exact intermediate_value_Icc hab hc ⟨by simpa [low, min_eq_left h] using als.le,
          by simpa [high,max_eq_right h] using cross⟩
      · exact intermediate_value_Icc' hab hc ⟨by simpa [low,min_eq_right h] using als.le,
          by simpa [high,max_eq_left h] using cross⟩
    obtain ⟨τ,hτ,atτ⟩ := image
    refine ⟨τ,hτ,fun u v hu _ hv miss => cell hu hv ?_⟩
    have side : τ ≤ u ∨ v ≤ τ := by
      by_contra! h
      exact miss ⟨h.1,h.2⟩
    rcases hm with h | h <;> rcases side with left | right
    · right; intro t ht; rw [← atτ]; exact h hτ ⟨hu.trans ht.1,ht.2.trans hv⟩ (left.trans ht.1)
    · left; intro t ht; rw [← atτ]; exact h ⟨hu.trans ht.1,ht.2.trans hv⟩ hτ (ht.2.trans right)
    · left; intro t ht; rw [← atτ]; exact h hτ ⟨hu.trans ht.1,ht.2.trans hv⟩ (left.trans ht.1)
    · right; intro t ht; rw [← atτ]; exact h ⟨hu.trans ht.1,ht.2.trans hv⟩ hτ (ht.2.trans right)
  · exact ⟨a,a_in,fun _ _ hu _ hv _ => cell hu hv (Or.inl (fun _ ht =>
      (bounds ⟨hu.trans ht.1,ht.2.trans hv⟩).2.trans (le_of_not_ge cross)))⟩

theorem common_seam_free_window {A : Type*} [Fintype A] {a b : ℝ} (hab : a < b)
    (X : A → ℝ → ℝ) (hc : ∀ i, ContinuousOn (X i) (Icc a b))
    (hm : ∀ i, MonotoneOn (X i) (Icc a b) ∨ AntitoneOn (X i) (Icc a b))
    (span : ∀ i, |X i b-X i a| < 1) :
    ∃ u v, a ≤ u ∧ v ≤ b ∧ (b-a)/(Fintype.card A + 1) ≤ v-u ∧
      ∀ i, ∃ k : ℤ, ∀ t ∈ Icc u v, X i t-k ∈ Icc (0:ℝ) 1 := by
  classical
  choose τ inside works using fun i => one_seam hab.le (X i) (hc i) (hm i) (span i)
  let marks : Finset ℝ := Finset.univ.image τ
  obtain ⟨u,v,hu,hv,hwidth,miss⟩ := avoid_marks a b hab marks
  have count : marks.card ≤ Fintype.card A := (Finset.card_image_le).trans_eq Finset.card_univ
  have lower : (b-a)/(Fintype.card A + 1) ≤ v-u := by
    rw [hwidth]
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr hab.le) (by positivity) (by exact_mod_cast Nat.add_le_add_right count 1)
  have uv : u ≤ v := by have := div_pos (sub_pos.mpr hab) (by positivity : (0:ℝ) < Fintype.card A + 1); linarith
  refine ⟨u,v,hu,hv,lower,fun i => works i u v hu uv hv (miss _ ?_)⟩
  exact Finset.mem_image.mpr ⟨i,mem_univ _,rfl⟩

#print axioms avoid_marks
#print axioms common_seam_free_window

end Marsh.EndpointWindows

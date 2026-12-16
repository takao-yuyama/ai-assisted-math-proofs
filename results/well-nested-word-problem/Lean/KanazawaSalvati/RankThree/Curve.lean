import KanazawaSalvati.RankThree.Oscillation
import KanazawaSalvati.RankThree.Layouts

/-!
Three perturbed sides of a truncated triangle, read from an interior point
of the bottom side. The four rough pieces use one continuous profile that
vanishes at the joins. The piecewise formulas are in oblique coordinates.
-/

namespace WellNestedWordProblem.MCFG.RankThree

open Set BigOperators
open scoped Topology NNReal

abbrev Plane := ℝ × ℝ

def clamp (u : ℝ) : ℝ := max 0 (min 1 u)

theorem clamp_le (u : ℝ) : clamp u ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem clamp_nonneg (u : ℝ) : 0 ≤ clamp u := le_max_left _ _

theorem clamp_zero {u : ℝ} (h : u ≤ 0) : clamp u = 0 :=
  max_eq_left ((min_le_right 1 u).trans h)

theorem clamp_one {u : ℝ} (h : 1 ≤ u) : clamp u = 1 := by
  simp [clamp, min_eq_left h]

theorem clamp_eq {u : ℝ} (h : u ∈ Icc 0 1) : clamp u = u := by
  rw [clamp, min_eq_right h.2, max_eq_right h.1]

def atTime (t : ℝ) : Time :=
  ⟨max 0 (min 7 t), le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

@[simp] theorem atTime_val {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 7) :
    (atTime t).val = t := by
  simp [atTime, min_eq_right ht.2, max_eq_right ht.1]

theorem continuous_atTime : Continuous atTime := by
  apply Continuous.subtype_mk
  change Continuous (fun t : ℝ => max 0 (min 7 t))
  fun_prop

def direction : Fin 7 → Plane :=
  ![(2,0),(1,1),(0,4),(-1,0),(-4,-4),(0,-1),(2,0)]

def normal : Fin 7 → Plane :=
  ![(-1,-2),(0,0),(2,1),(0,0),(-1,1),(0,0),(-1,-2)]

def vertex : Fin 7 → Plane :=
  ![(3,0),(5,0),(6,1),(6,5),(5,5),(1,1),(1,0)]

def pieceParam (i : Fin 7) (t : ℝ) : Time :=
  atTime ((i.val : ℝ) + clamp (t - i.val))

theorem pieceParam_of_mem {i : Fin 7} {t : ℝ} (ht : t ∈ Icc (i.val : ℝ) (i.val+1)) :
    pieceParam i t = atTime t := by
  unfold pieceParam
  rw [clamp_eq (by exact ⟨sub_nonneg.mpr ht.1, sub_le_iff_le_add'.mpr ht.2⟩)]
  congr 1
  ring

noncomputable def pieceTerm (f : Profile) (i : Fin 7) (t : ℝ) : Plane :=
  clamp (t - i.val) • direction i + f (pieceParam i t) • normal i

noncomputable def curve (f : Profile) (t : ℝ) : Plane :=
  vertex 0 + ∑ i, pieceTerm f i t

theorem continuous_curve (f : Profile) : Continuous (curve f) := by
  unfold curve
  apply continuous_const.add (continuous_finsetSum _ ?_)
  intro i _
  have hc : Continuous (fun t : ℝ => clamp (t-i.val)) := by unfold clamp; fun_prop
  have ht : Continuous (pieceParam i) := continuous_atTime.comp (continuous_const.add hc)
  exact (hc.smul continuous_const).add ((f.continuous.comp ht).smul continuous_const)

private theorem pieceTerm_before (f : Profile) (hz : ∀ i, f (corner i) = 0) {j : Fin 7} {t : ℝ}
    (ht : (j.val : ℝ) + 1 ≤ t) : pieceTerm f j t = direction j := by
  have h := clamp_one (by linarith : 1 ≤ t - j.val)
  have he : pieceParam j t = corner j.succ := by
    unfold pieceParam
    rw [h]
    apply Subtype.ext
    change (atTime (j.val + (1 : ℝ))).val = (j.succ.val : ℝ)
    rw [atTime_val]
    · norm_num
    · constructor
      · positivity
      · exact_mod_cast (by omega : j.val+1 ≤ 7)
  simp [pieceTerm, h, he, hz]

private theorem pieceTerm_after (f : Profile) (hz : ∀ i, f (corner i) = 0) {j : Fin 7} {t : ℝ}
    (ht : t ≤ (j.val : ℝ)) : pieceTerm f j t = 0 := by
  have h := clamp_zero (sub_nonpos.mpr ht)
  have he : pieceParam j t = corner j.castSucc := by
    unfold pieceParam
    rw [h, add_zero]
    apply Subtype.ext
    apply atTime_val
    exact ⟨Nat.cast_nonneg _, by exact_mod_cast j.isLt.le⟩
  simp [pieceTerm, h, he, hz]

theorem curve_on_piece (f : Profile) (hz : ∀ i, f (corner i) = 0) {i : Fin 7} {t : ℝ}
    (ht : t ∈ Icc (i.val : ℝ) (i.val+1)) :
    curve f t = vertex i + (t - i.val) • direction i + f (atTime t) • normal i := by
  classical
  have h1 : pieceTerm f i t = (t - i.val) • direction i + f (atTime t) • normal i := by
    unfold pieceTerm
    rw [pieceParam_of_mem ht, clamp_eq]
    exact ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩
  have hsum : (∑ j, pieceTerm f j t) =
      ∑ j : Fin 7, ((if j < i then direction j else 0) + (if j = i then pieceTerm f i t else 0)) := by
    apply Finset.sum_congr rfl
    intro j _
    rcases lt_trichotomy j i with hj | rfl | hj
    · have hl : (j.val : ℝ)+1 ≤ i.val := by exact_mod_cast Nat.succ_le_of_lt hj
      simp [hj, ne_of_lt hj, pieceTerm_before f hz (hl.trans ht.1)]
    · simp
    · have hl : (i.val : ℝ)+1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt hj
      simp [not_lt_of_ge hj.le, ne_of_gt hj, pieceTerm_after f hz (ht.2.trans hl)]
  have hv : vertex 0 + (∑ j : Fin 7, if j < i then direction j else 0) = vertex i := by
    fin_cases i <;> norm_num [Fin.sum_univ_succ, direction, vertex, Prod.add_def]
  unfold curve
  rw [hsum, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← add_assoc, hv, h1, ← add_assoc]

theorem curve_closed (f : Profile) (hz : ∀ i, f (corner i) = 0) :
    curve f 0 = curve f 7 := by
  have h0 : atTime 0 = corner 0 := by ext; norm_num [atTime, corner]
  have h7 : atTime 7 = corner 7 := by ext; norm_num [atTime, corner]
  rw [curve_on_piece f hz (i := 0) (by norm_num), curve_on_piece f hz (i := 6) (by norm_num)]
  norm_num [h0, h7, hz, direction, vertex, Prod.add_def, Prod.smul_def]

theorem exists_piece {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 7) :
    ∃ i : Fin 7, t ∈ Icc (i.val : ℝ) (i.val+1) := by
  by_cases h : t < 1
  · exact ⟨0, by simpa using ⟨ht.1, h.le⟩⟩
  by_cases h₁ : t < 2
  · exact ⟨1, by norm_num; exact ⟨le_of_not_gt h, h₁.le⟩⟩
  by_cases h₂ : t < 3
  · exact ⟨2, by norm_num; exact ⟨le_of_not_gt h₁, h₂.le⟩⟩
  by_cases h₃ : t < 4
  · exact ⟨3, by norm_num; exact ⟨le_of_not_gt h₂, h₃.le⟩⟩
  by_cases h₄ : t < 5
  · exact ⟨4, by norm_num; exact ⟨le_of_not_gt h₃, h₄.le⟩⟩
  by_cases h₅ : t < 6
  · exact ⟨5, by norm_num; exact ⟨le_of_not_gt h₄, h₅.le⟩⟩
  exact ⟨6, by norm_num; exact ⟨le_of_not_gt h₅, ht.2⟩⟩

set_option maxHeartbeats 2000000 in
theorem curve_injective_circular (f : Profile) (hz : ∀ i, f (corner i) = 0)
    (hf : ‖f‖ < 1/100) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 7) (ht : t ∈ Icc (0 : ℝ) 7)
    (hle : s ≤ t) (he : curve f s = curve f t) :
    s = t ∨ (s = 0 ∧ t = 7) := by
  obtain ⟨i, hi⟩ := exists_piece hs
  obtain ⟨j, hj⟩ := exists_piece ht
  rw [curve_on_piece f hz hi, curve_on_piece f hz hj] at he
  obtain ⟨hsl,hsu⟩ := hi
  obtain ⟨htl,htu⟩ := hj
  have hbound (x : Time) : -(1/100 : ℝ) < f x ∧ f x < 1/100 :=
    abs_lt.mp ((f.norm_coe_le_norm x).trans_lt hf)
  obtain ⟨hfl,hfu⟩ := hbound (atTime s)
  obtain ⟨hgl,hgu⟩ := hbound (atTime t)
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  clear he hf
  fin_cases i <;> fin_cases j <;>
    norm_num [direction, vertex, normal, Prod.add_def, Prod.smul_def, smul_eq_mul] at hsl hsu htl htu hx hy <;>
    first
    | exfalso; linarith
    | left; apply le_antisymm hle; linarith
    | right; constructor <;> linarith

end WellNestedWordProblem.MCFG.RankThree

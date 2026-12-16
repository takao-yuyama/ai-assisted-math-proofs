import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-!
A continuous function with local oscillations that dominate any monotone
sampling outside the chosen interval. This provides the no-cancellation
feature of the fractal arcs via a Baire construction on a compact interval.
-/

namespace WellNestedWordProblem.MCFG.RankThree

open Set Filter BigOperators
open scoped Topology NNReal

abbrev Time := Icc (0 : ℝ) 7
abbrev Profile := C(Time, ℝ)

def corner (i : Fin 8) : Time := ⟨i.val, by constructor <;> norm_cast <;> omega⟩

def variation {X E : Type*} [PseudoMetricSpace E] (f : X → E) (n : ℕ)
    (x : ℕ → X) : ℝ := ∑ j ∈ Finset.range n, dist (f (x (j+1))) (f (x j))

theorem variation_nonneg {X E : Type*} [PseudoMetricSpace E] (f : X → E)
    (n : ℕ) (x : ℕ → X) : 0 ≤ variation f n x :=
  Finset.sum_nonneg fun _ _ => dist_nonneg

theorem variation_of_lipschitz {E : Type*} [PseudoMetricSpace E] {f : Time → E}
    {K : ℝ≥0} (hf : LipschitzWith K f) (n : ℕ) {x : ℕ → Time}
    (hm : Monotone x ∨ Antitone x) : variation f n x ≤ 7 * K := by
  unfold variation
  calc
    _ ≤ ∑ j ∈ Finset.range n, (K : ℝ) * dist (x (j+1)) (x j) :=
      Finset.sum_le_sum fun j _ => hf.dist_le_mul _ _
    _ = (K : ℝ) * ∑ j ∈ Finset.range n, dist (x (j+1)) (x j) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ 7 * K := by
      have hb : (∑ j ∈ Finset.range n, dist (x (j+1)) (x j)) ≤ 7 := by
        rcases hm with hm | hm
        · have ha (j : ℕ) : |(x (j+1) : ℝ) - (x j : ℝ)| = (x (j+1) : ℝ) - (x j : ℝ) :=
            abs_of_nonneg (sub_nonneg.mpr (hm (Nat.le_succ j)))
          simp only [Subtype.dist_eq, Real.dist_eq, ha]
          have he (m : ℕ) : (∑ j ∈ Finset.range m, ((x (j+1) : ℝ) - (x j : ℝ))) =
              (x m : ℝ) - (x 0 : ℝ) := by
            induction m with
            | zero => simp
            | succ m ih => rw [Finset.sum_range_succ, ih]; ring
          rw [he n]
          exact sub_le_iff_le_add.mpr (le_add_of_le_of_nonneg (x n).prop.2 (x 0).prop.1)
        · have ha (j : ℕ) : |(x j : ℝ) - (x (j+1) : ℝ)| = (x j : ℝ) - (x (j+1) : ℝ) :=
            abs_of_nonneg (sub_nonneg.mpr (hm (Nat.le_succ j)))
          simp only [dist_comm (x (_+1)), Subtype.dist_eq, Real.dist_eq, ha, Finset.sum_range_sub']
          exact sub_le_iff_le_add.mpr (le_add_of_le_of_nonneg (x 0).prop.2 (x n).prop.1)
      rw [mul_comm (7 : ℝ)]
      exact mul_le_mul_of_nonneg_left hb K.prop

theorem variation_dist_bound (f g : Profile) (n : ℕ) (x : ℕ → Time) :
    variation f n x ≤ variation g n x + 2 * n * dist f g := by
  unfold variation
  have h : ∀ j, dist (f (x (j+1))) (f (x j)) ≤
      dist (g (x (j+1))) (g (x j)) + 2 * dist f g := by
    intro j
    have h₁ := f.dist_apply_le_dist (g := g) (x (j+1))
    have h₂ := f.dist_apply_le_dist (g := g) (x j)
    have h₃ := dist_triangle4 (f (x (j+1))) (g (x (j+1))) (g (x j)) (f (x j))
    rw [dist_comm (g (x j))] at h₃
    linarith
  calc
    _ ≤ ∑ j ∈ Finset.range n, (dist (g (x (j+1))) (g (x j)) + 2 * dist f g) :=
      Finset.sum_le_sum fun j _ => h j
    _ = _ := by simp [Finset.sum_add_distrib]; ring

abbrev Box := {p : ℚ × ℚ //
  0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 7 ∧
    ∀ i : Fin 8, ¬ ((p.1 : ℝ) < (corner i : ℝ) ∧ (corner i : ℝ) < (p.2 : ℝ))}

def Box.inside (b : Box) (x : Time) : Prop := (b.val.1 : ℝ) < x.val ∧ x.val < (b.val.2 : ℝ)

theorem Box.corner_out (b : Box) (i : Fin 8) : ¬ b.inside (corner i) := b.prop.2.2.2 i

def Dominates (f : Profile) (b : Box) (M : ℕ) : Prop :=
  ∃ (n : ℕ) (x : ℕ → Time), (∀ j ≤ n, b.inside (x j)) ∧
    (∀ i < n, x i < x (i+1)) ∧
    ∀ y : ℕ → Time, (Monotone y ∨ Antitone y) → (∀ j ≤ n, ¬ b.inside (y j)) →
      (M : ℝ) * (1 + variation f n y) < variation f n x

private def lipProfiles : Set Profile :=
  {f | (∀ i, f (corner i) = 0) ∧ ∃ K, LipschitzWith K f}

private abbrev ProfileSpace := closure lipProfiles

private local instance : CompleteSpace Profile :=
  (ContinuousMap.isometryEquivBoundedOfCompact (α := Time) (β := ℝ)).completeSpace

private local instance : IsClosed (closure lipProfiles) := isClosed_closure

private theorem zero_mem_profiles : (0 : Profile) ∈ lipProfiles := by
  exact ⟨fun _ => rfl, ⟨0, LipschitzWith.const 0⟩⟩

private def modelZero : ProfileSpace := ⟨0, subset_closure zero_mem_profiles⟩

private theorem model_corner_zero (f : ProfileSpace) (i : Fin 8) : f.val (corner i) = 0 := by
  have h : IsClosed {g : Profile | g (corner i) = 0} :=
    isClosed_eq (by fun_prop) continuous_const
  exact closure_minimal (fun g hg => hg.1 i) h f.prop

private theorem exists_pulse (b : Box) (n : ℕ) (A : ℝ) (hA : 0 < A) :
    ∃ (p : Profile) (x : ℕ → Time), (∃ K, LipschitzWith K p) ∧
      ‖p‖ ≤ A ∧ (∀ t, ¬ b.inside t → p t = 0) ∧
      Monotone x ∧ (∀ j ≤ n, b.inside (x j)) ∧
      (∀ j < n, x j < x (j+1)) ∧
      ∀ j ≤ n, p (x j) = if j % 2 = 0 then A else 0 := by
  let a : ℝ := b.val.1
  let c : ℝ := b.val.2
  have ha : 0 ≤ a := by dsimp [a]; exact_mod_cast b.prop.1
  have hc : c ≤ 7 := by dsimp [c]; exact_mod_cast b.prop.2.2.1
  have hac : a < c := by dsimp [a,c]; exact_mod_cast b.prop.2.1
  let d : ℝ := (c-a)/(n+2)
  have hd : 0 < d := div_pos (sub_pos.mpr hac) (by positivity)
  have he : a + (n+2 : ℝ)*d = c := by dsimp [d]; field_simp; ring
  let atIndex (j : ℕ) : ℝ := a + (j+1 : ℝ)*d
  have hat (j : ℕ) (hj : j ≤ n) : a < atIndex j ∧ atIndex j < c := by
    have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
    dsimp [atIndex]
    constructor <;> nlinarith
  let x : ℕ → Time := fun j =>
    ⟨atIndex (min n j), ⟨ha.trans (hat _ (min_le_left _ _)).1.le,
      (hat _ (min_le_left _ _)).2.le.trans hc⟩⟩
  have hx (j : ℕ) (hj : j ≤ n) : (x j).val = atIndex j := by simp [x, min_eq_right hj]
  let Z : Set ℝ := {t | t ≤ a ∨ c ≤ t ∨ ∃ j ≤ n, j % 2 = 1 ∧ t = atIndex j}
  have hZ : Z.Nonempty := ⟨a, Or.inl le_rfl⟩
  let φ : ℝ → ℝ := fun t => A * min 1 (d⁻¹ * Metric.infDist t Z)
  have hφ : ∃ K : ℝ≥0, LipschitzWith K φ := by
    have dpos : 0 ≤ d⁻¹ := inv_nonneg.mpr hd.le
    let D : ℝ≥0 := ⟨d⁻¹, dpos⟩
    let B : ℝ≥0 := ⟨A, hA.le⟩
    have mulLip (C : ℝ≥0) : LipschitzWith C (fun t : ℝ => (C : ℝ)*t) := by
      apply LipschitzWith.of_dist_le_mul
      intro t u
      rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul]
      have hc : |(C : ℝ)| = (C : ℝ) := abs_of_nonneg (NNReal.coe_nonneg _)
      exact le_of_eq (congrArg (fun x => x * |t-u|) hc)
    have h := (mulLip B).comp
      (((mulLip D).comp (Metric.lipschitz_infDist_pt (s := Z))).const_min 1)
    exact ⟨_, h⟩
  obtain ⟨K,hK⟩ := hφ
  let p : Profile := ⟨fun t => φ t.val, hK.continuous.comp continuous_subtype_val⟩
  have hφ_nonneg (t : ℝ) : 0 ≤ φ t := by
    exact mul_nonneg hA.le (le_min zero_le_one (mul_nonneg (inv_nonneg.mpr hd.le) Metric.infDist_nonneg))
  have hφ_le (t : ℝ) : φ t ≤ A := by
    simpa [φ] using mul_le_mul_of_nonneg_left
      (min_le_left (1 : ℝ) (d⁻¹ * Metric.infDist t Z)) hA.le
  have hor (t : ℝ) (ht : t ∈ Z) : φ t = 0 := by
    simp [φ, Metric.infDist_zero_of_mem ht]
  refine ⟨p,x,⟨K, by
    change LipschitzWith K (φ ∘ Subtype.val)
    simpa using hK.comp (LipschitzWith.subtype_val (Icc (0 : ℝ) 7))⟩,
    (p.norm_le hA.le).mpr (fun t => ?_), ?_, ?_, ?_, ?_, ?_⟩
  · change ‖φ t.val‖ ≤ A
    rw [Real.norm_eq_abs, abs_of_nonneg (hφ_nonneg _)]
    exact hφ_le _
  · intro t ht
    exact hor _ (by
      change t.val ≤ a ∨ c ≤ t.val ∨ _
      unfold Box.inside at ht
      push Not at ht
      exact (le_or_gt t.val a).elim Or.inl (fun h => Or.inr (Or.inl (ht h))))
  · intro i j hij
    have h : ((min n i : ℕ) : ℝ) ≤ (min n j : ℕ) := by
      exact_mod_cast min_le_min_left n hij
    change atIndex _ ≤ atIndex _
    dsimp [atIndex]
    linarith [mul_le_mul_of_nonneg_right h hd.le]
  · intro j hj
    unfold Box.inside
    rw [hx j hj]
    exact hat j hj
  · intro j hj
    change (x j).val < (x (j+1)).val
    rw [hx j hj.le, hx (j+1) (by omega)]
    dsimp [atIndex]
    push_cast
    linarith
  · intro j hj
    change φ (x j).val = _
    rw [hx j hj]
    split_ifs with hj'
    · have hlow : d ≤ Metric.infDist (atIndex j) Z := by
        apply (Metric.le_infDist hZ).mpr
        intro t ht
        change t ≤ a ∨ c ≤ t ∨ (∃ i ≤ n, i % 2 = 1 ∧ t = atIndex i) at ht
        rw [Real.dist_eq]
        rcases ht with h | h | ⟨i, hi, hio, rfl⟩
        · apply le_abs.mpr; left
          have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
          dsimp [atIndex]; nlinarith
        · apply le_abs.mpr; right
          have hn : (j : ℝ) ≤ n := by exact_mod_cast hj
          dsimp [atIndex]; nlinarith
        · have hne : i ≠ j := by omega
          rcases lt_or_gt_of_ne hne with hij | hji
          · apply le_abs.mpr; left
            have hjn : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hij
            dsimp [atIndex]; nlinarith
          · apply le_abs.mpr; right
            have hjn : (j : ℝ) + 1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt hji
            dsimp [atIndex]; nlinarith
      have hm := mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hd.le)
      rw [inv_mul_cancel₀ hd.ne'] at hm
      simp [φ, min_eq_left hm]
    · exact hor _ (Or.inr (Or.inr ⟨j,hj,by omega,rfl⟩))

private theorem dense_dominates (b : Box) (M : ℕ) :
    Dense (interior {f : ProfileSpace | Dominates f.val b M}) := by
  intro f
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨g,hg,hfg⟩ := Metric.mem_closure_iff.mp f.prop (ε/3) (by positivity)
  obtain ⟨K,hK⟩ := hg.2
  let A := ε/3
  obtain ⟨n,hn⟩ := exists_nat_gt (((M : ℝ) * (1 + 7 * K) + 7 * K + 1) / A)
  have hA : 0 < A := by positivity
  have hn' : (M : ℝ) * (1 + 7*K) + 7*K + 1 < n * A := (div_lt_iff₀ hA).mp hn
  obtain ⟨p,x,⟨J,hJ⟩,hp,hzero,hm,hx,hxs,halt⟩ := exists_pulse b n A hA
  let q := g + p
  have hq : q ∈ lipProfiles := by
    change (∀ i, (g + p) (corner i) = 0) ∧ _
    exact ⟨fun i => by simp [hg.1 i, hzero _ (b.corner_out i)],
      ⟨K + J, hK.add hJ⟩⟩
  let q' : ProfileSpace := ⟨q, subset_closure hq⟩
  refine ⟨q', ?_, ?_⟩
  · rw [mem_interior_iff_mem_nhds]
    let δ : ℝ := 1 / (4 * (n+1) * (M+1))
    have hδ : 0 < δ := by positivity
    refine Filter.mem_of_superset (Metric.ball_mem_nhds q' hδ) fun z hz => ?_
    have hz' : dist z.val q < δ := hz
    have hol : variation p n x = n * A := by
      unfold variation
      rw [show (∑ j ∈ Finset.range n, dist (p (x (j+1))) (p (x j))) =
        ∑ _ ∈ Finset.range n, A from ?_]
      · simp
      · apply Finset.sum_congr rfl
        intro j hj
        have h := Finset.mem_range.mp hj
        rw [halt _ h.le, halt _ (by omega)]
        by_cases he : j % 2 = 0
        · have hne : (j+1) % 2 ≠ 0 := by omega
          simp [he, hne, Real.dist_eq, abs_of_nonneg hA.le]
        · have he' : (j+1) % 2 = 0 := by omega
          simp [he, he', abs_of_nonneg hA.le]
    have hlo : n * A ≤ variation q n x + 7 * K := by
      rw [← hol]
      calc
        variation p n x ≤ variation q n x + variation g n x := by
          unfold variation
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_le_sum
          intro j _
          have he : p (x (j+1)) - p (x j) =
              (q (x (j+1)) - q (x j)) - (g (x (j+1)) - g (x j)) := by
            simp [q]
            ring
          simp only [Real.dist_eq, he]
          exact abs_sub _ _
        _ ≤ _ := add_le_add_right (variation_of_lipschitz hK n (Or.inl hm)) _
    refine ⟨n,x,hx,hxs,fun y hy hyb => ?_⟩
    have hyq : variation q n y = variation g n y := by
      unfold variation
      apply Finset.sum_congr rfl
      intro j hj
      have ha := Finset.mem_range.mp hj
      simp [q, hzero _ (hyb j ha.le), hzero _ (hyb (j+1) (by omega))]
    have hb := variation_of_lipschitz hK n hy
    have hxz := variation_dist_bound q z.val n x
    have hyz := variation_dist_bound z.val q n y
    rw [hyq] at hyz
    rw [dist_comm q z.val] at hxz
    have htol : 2 * (n : ℝ) * (M+1) * dist z.val q ≤ 1 := by
      apply le_trans (mul_le_mul_of_nonneg_left hz'.le (by positivity)) 
      dsimp [δ]
      have hden : (4*(n+1 : ℝ)*(M+1)) > 0 := by positivity
      rw [mul_one_div]
      apply (div_le_iff₀ hden).mpr
      nlinarith [mul_nonneg (Nat.cast_nonneg n : 0 ≤ (n : ℝ)) (Nat.cast_nonneg M : 0 ≤ (M : ℝ))]
    nlinarith [mul_le_mul_of_nonneg_left hyz (Nat.cast_nonneg M),
      mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg M)]
  · change dist f.val q < ε
    have he : dist g q = ‖p‖ := by
      rw [dist_comm, dist_eq_norm]
      simp [q]
    dsimp [A] at hp
    linarith [dist_triangle f.val g q]

theorem exists_dominant_profile :
    ∃ f : Profile, ‖f‖ < 1/100 ∧ (∀ i, f (corner i) = 0) ∧
      ∀ b M, Dominates f b M := by
  let C : Box × ℕ → Set ProfileSpace := fun p =>
    interior {f : ProfileSpace | Dominates f.val p.1 p.2}
  have hd : Dense (⋂ p, C p) :=
    dense_iInter_of_isOpen (fun _ => isOpen_interior) (fun p => dense_dominates p.1 p.2)
  have hm : modelZero ∈ closure (⋂ p, C p) := hd modelZero
  obtain ⟨f,hf,h⟩ := Metric.mem_closure_iff.mp hm (1/100) (by norm_num)
  refine ⟨f.val, ?_, model_corner_zero f, fun b M => ?_⟩
  · change dist (0 : Profile) f.val < 1/100 at h
    simpa using h
  · have hdom : f ∈ {g : ProfileSpace | Dominates g.val b M} :=
      interior_subset (s := {g : ProfileSpace | Dominates g.val b M}) (mem_iInter.mp hf (b,M))
    exact hdom

end WellNestedWordProblem.MCFG.RankThree

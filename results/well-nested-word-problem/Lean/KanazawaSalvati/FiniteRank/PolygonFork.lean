import KanazawaSalvati.FiniteRank.Polygon
import KanazawaSalvati.FiniteRank.Transfer

/-! Short pieces of a square ripple have a common positive projection.
When its direction changes, the scalar ripple vanishes at an intervening anchor.
Thus a discontinuous direction field introduces no loss at cell boundaries. -/

namespace WellNestedWordProblem.MCFG.FiniteRank.Polygon

open WellNestedWordProblem.MCFG.RankThree Set BigOperators Real

private theorem anchored_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → ℝ} {W : ℝ → E} {Q A K s t : ℝ} (band : Band Q A F)
    (hst : s ≤ t) (hs : ‖W s‖ ≤ K) (ht : ‖W t‖ ≤ K)
    (jump : W s ≠ W t → ∃ c ∈ Icc s t, F c = 0) :
    ‖F t • W t - F s • W s‖ ≤ (Q*K)*(t-s) := by
  by_cases hw : W s = W t
  · rw [hw,← sub_smul,norm_smul,Real.norm_eq_abs]
    have h := band.lip t s
    rw [abs_of_nonneg (sub_nonneg.mpr hst)] at h
    exact (mul_le_mul h ht (norm_nonneg _) ((abs_nonneg _).trans h)).trans_eq (by ring)
  · obtain ⟨c,hc,hz⟩ := jump hw
    have hl := band.lip c s
    have hr := band.lip t c
    rw [hz,zero_sub,abs_neg,abs_of_nonneg (sub_nonneg.mpr hc.1)] at hl
    rw [hz,sub_zero,abs_of_nonneg (sub_nonneg.mpr hc.2)] at hr
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_smul,Real.norm_eq_abs]
    have h₁ := mul_le_mul hl hs (norm_nonneg _) ((abs_nonneg _).trans hl)
    have h₂ := mul_le_mul hr ht (norm_nonneg _) ((abs_nonneg _).trans hr)
    linarith only [h₁,h₂]

private theorem det_smul (p v : Plane) (c : ℝ) : det p (c • v) = c * det p v := by
  change p.1*(c*v.2)-p.2*(c*v.1) = c*(p.1*v.2-p.2*v.1)
  ring

private theorem dir_bound {V : PlanePath} {a t η ρ : ℝ} (ht : |t-a| ≤ ρ)
    (hV : ‖V t-square t‖ ≤ η) : |det (square a) (V t)| ≤ 2*(η+2*ρ) := by
  have he : det (square a) (V t) = det (square a) (V t - square a) := by simp [det]; ring
  have hl := square_lip t a
  have htri := norm_sub_le_norm_sub_add_norm_sub (V t) (square t) (square a)
  have hn := abs_det_le (square a) (V t-square a)
  rw [norm_square] at hn
  rw [he]
  linarith [abs_nonneg (t-a)]

private theorem local_gain {anchors : Finset ℝ} {V : PlanePath} {Q A η ρ : ℝ} {F : ℝ → ℝ}
    (hF : Band Q A F) (hsmall : ρ ≤ 1/64)
    (hcost : Q*(2*(η+2*ρ)) ≤ 1/8)
    (jump : ∀ x y : ℝ, x ≤ y → V x ≠ V y → ∃ c ∈ anchors, c ∈ Icc x y)
    (nearby : ∀ x ∈ Icc (0:ℝ) 7, ‖V x - square x‖ ≤ η)
    (hz : ∀ c ∈ anchors, F c = 0)
    {a s t : ℝ} (hs : s ∈ Icc (0:ℝ) 7) (ht : t ∈ Icc (0:ℝ) 7)
    (has : |s-a| ≤ ρ) (hat : |t-a| ≤ ρ) (hst : s ≤ t) :
    (1/4)*(t-s) ≤ projection (square a) ((square t+F t • V t)-(square s+F s • V s)) := by
  let W := fun x => det (square a) (V x)
  have cost := anchored_smul (W := W) hF hst
    (dir_bound has (nearby _ hs)) (dir_bound hat (nearby _ ht)) (fun h => by
      obtain ⟨c,hc,hm⟩ := jump s t hst (fun he => h (congrArg (det (square a)) he))
      exact ⟨c,hm,hz _ hc⟩)
  change |F t * det (square a) (V t) - F s * det (square a) (V s)| ≤ _ at cost
  have hl := square_projection_centered has hat hst hsmall
  rw [map_sub,map_add,map_add]
  change _ ≤ det _ _ + det _ _ - (det _ _ + det _ _)
  rw [det_smul,det_smul]
  change _ ≤ projection (square a) (square t-square s) at hl
  rw [map_sub] at hl
  change _ ≤ det _ _ - det _ _ at hl
  linarith only [hl,(abs_le.mp cost).1,mul_le_mul_of_nonneg_right hcost (sub_nonneg.mpr hst)]

private theorem square_arc_lower (a : CircularArc) :
    4*min (mass a.spans) (7-mass a.spans)/7 ≤ ‖displacement square a.spans‖ := by
  have chord (x y : ℝ) (hxy : x ≤ y) (hu : y-x ≤ 7) :
      4*min (y-x) (7-(y-x))/7 ≤ ‖square y-square x‖ := by
    by_cases h : y-x ≤ 7/2
    · rw [min_eq_left (by linarith)]
      simpa only [add_sub_cancel] using square_chord (a := x) (d := y-x) (sub_nonneg.mpr hxy) h
    · rw [min_eq_right (by linarith),norm_sub_rev]
      have hb := square_chord (a := y) (d := 7-(y-x)) (by linarith) (by linarith)
      rwa [show y+(7-(y-x)) = x+7 by ring,square_periodic] at hb
  exact arc_chord_lower (by simpa using (square_periodic 0).symm)
    (fun hs ht hst => chord _ _ hst (by linarith [hs.1,ht.2])) a

/-- Directions may jump at anchors, where the scalar profile is zero. -/
theorem anchored_profile_lip {anchors : Finset ℝ} {V : PlanePath} {Q A : ℝ} {F : ℝ → ℝ}
    (hF : Band Q A F) (unit : ∀ x, ‖V x‖ = 1)
    (jump : ∀ x y : ℝ, x ≤ y → V x ≠ V y → ∃ c ∈ anchors, c ∈ Icc x y)
    (hz : ∀ c ∈ anchors, F c = 0) (x y : ℝ) :
    ‖(square y+F y • V y)-(square x+F x • V x)‖ ≤ (2+Q)*|y-x| := by
  wlog hxy : x ≤ y generalizing x y
  · simpa only [norm_sub_rev (square x+F x • V x),abs_sub_comm x] using this y x (le_of_not_ge hxy)
  have hw := anchored_smul hF hxy (unit x).le (unit y).le (fun h => by
    obtain ⟨c,hc,hm⟩ := jump x y hxy h
    exact ⟨c,hm,hz _ hc⟩)
  rw [show (square y+F y • V y)-(square x+F x • V x) =
    (square y-square x)+(F y • V y-F x • V x) by abel]
  have hs := square_lip y x
  rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at hs ⊢
  exact (norm_add_le _ _).trans (by linarith)

/-- Time and tolerances are uniform across all finite ranks and all anchored
direction fields that approximate the parameterized square. -/
theorem uniform_polygon_fork (Q : ℝ) (hQ : 0 ≤ Q) :
    ∃ η > 0, ∃ A > 0, ∃ T > 0, T ≤ 1 ∧ ∃ E > 0, ∀ (anchors : Finset ℝ) (V : PlanePath),
      (∀ x, ‖V x‖ = 1) →
      (∀ x y : ℝ, x ≤ y → V x ≠ V y → ∃ c ∈ anchors, c ∈ Icc x y) →
      (∀ x ∈ Icc (0:ℝ) 7, ‖V x-square x‖ ≤ η) →
      ∀ {F : ℝ → ℝ}, Band Q A F → (∀ c ∈ anchors, F c = 0) →
        ∀ r, Fork r (fun x => square x + F x • V x) T E 8 := by
  let ρ := 1/(128*(Q+1))
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have heq : 128*(Q+1)*ρ = 1 := by dsimp [ρ]; field_simp
  have hρ' : ρ ≤ 1/64 := by nlinarith [mul_nonneg hQ hρ.le]
  have hcost : Q*(2*(ρ+2*ρ)) ≤ 1/8 := by nlinarith
  let e := 4 * min ρ 2 / 7
  have he : 0 < e := by dsimp [e]; positivity
  let M := 2+Q
  have hM : 0 ≤ M := by dsimp [M]; linarith
  obtain ⟨T,hT,hT',E,hE,fork⟩ := uniform_fork_of_arc_bounds (ρ := ρ) (half_pos he) hM
  refine ⟨ρ,hρ,e/8,by positivity,T,hT,hT',E,hE,?_⟩
  intro anchors V unit jump nearby F band hz r
  let γ := fun x => square x+F x • V x
  apply fork γ (fun x y _ _ => anchored_profile_lip band unit jump hz x y)
  · intro a long len
    have lower : e ≤ ‖displacement square a.spans‖ := by
      apply le_trans _ (square_arc_lower a)
      dsimp [e]
      linarith [min_le_min long (show 2 ≤ 7-mass a.spans by linarith)]
    have close (x : ℝ) (hx : x ∈ Icc (0:ℝ) 7) : ‖square x-γ x‖ ≤ e/8 := by
      simpa [γ,norm_smul,Real.norm_eq_abs,unit,abs_of_nonneg (band.nonneg x hx)] using band.bounded x hx
    have near := disp_close (I := a.spans)
      (fun i => close _ ⟨(arc_span_bounds a i).1,(a.valid_span i).trans (arc_span_bounds a i).2⟩)
      (fun i => close _ ⟨(arc_span_bounds a i).1.trans (a.valid_span i),(arc_span_bounds a i).2⟩)
    simp only [Fintype.card_fin,Nat.cast_ofNat] at near
    linarith only [lower,near,norm_le_norm_sub_add (displacement square a.spans) (displacement γ a.spans)]
  intro p a short
  have wrap : projection (square 7) = projection (square 0) := by
    rw [show square 7 = square 0 by simpa using square_periodic 0]
  have bound (a : ℝ) (v : Plane) : projection (square a) v ≤ 2*‖v‖ := by
    have hb := abs_det_le (square a) v
    rw [norm_square] at hb
    change det (square a) v ≤ _
    exact (le_abs_self _).trans (by simpa using hb)
  apply le_trans (short_mass_of_projection (by norm_num : (0:ℝ)<1/4) (fun a => projection (square a))
    wrap bound (fun hs ht has hat hst => local_gain band hρ' hcost jump nearby hz hs ht has hat hst) p a short)
    (by norm_num [γ])

end WellNestedWordProblem.MCFG.FiniteRank.Polygon

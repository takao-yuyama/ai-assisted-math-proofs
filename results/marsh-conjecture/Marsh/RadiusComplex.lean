import Marsh.GeometrySetup
import Marsh.TileSweepWindow

/-! The Euclidean circle used by the weighted-clock bound and the max-norm
plane used by compactness represent the same parametrized curve. -/

namespace Marsh.RadiusComplex

open Set EqualChordMass DyadicEqualChords RadiusPerturbations TypedCompactness
open WeightedClock.Dyadic TileSweepWindow

def toComplex : Endpoints →+ ℂ where
  toFun z := ⟨z.1,z.2⟩
  map_zero' := rfl
  map_add' := by intros; rfl

def toPlane (z : ℂ) : Endpoints := (z.re,z.im)

@[simp] theorem toComplex_plane (z : ℂ) : toComplex (toPlane z) = z := rfl
@[simp] theorem toPlane_complex (p : Endpoints) : toPlane (toComplex p) = p := rfl

noncomputable def direction (t : ℝ) : ℂ := Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)

theorem direction_unit (x : ℝ) : ‖direction x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem direction_periodic : Function.Periodic direction 1 := by
  intro x
  unfold direction
  rw [show 2*Real.pi*(x+1) = 2*Real.pi*x + 2*Real.pi by ring,Complex.ofReal_add,add_mul,Complex.exp_add]
  simp [Complex.exp_two_pi_mul_I]

theorem direction_lip (x y : ℝ) : ‖direction x-direction y‖ ≤ (2*Real.pi)*|x-y| := by
  have split : direction x-direction y =
      direction y*(Complex.exp (Complex.I*((2*Real.pi*(x-y) : ℝ) : ℂ))-1) := by
    rw [mul_sub,mul_one]
    unfold direction
    rw [← Complex.exp_add]
    push_cast
    congr 2; ring
  rw [split,norm_mul,direction_unit,one_mul]
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2*Real.pi*(x-y))
  simpa [Real.norm_eq_abs,abs_mul,Real.pi_pos.le] using h

noncomputable def clip (x : ℝ) : ℝ := max (min x 1) 0

theorem clip_mem (x : ℝ) : clip x ∈ Icc 0 1 :=
  ⟨le_max_right _ _,max_le (min_le_right ..) zero_le_one⟩

theorem clip_eq {x : ℝ} (hx : x ∈ Icc 0 1) : clip x = x :=
  by simp [clip,min_eq_left hx.2,max_eq_left hx.1]

theorem clip_lip (x y : ℝ) : |clip x-clip y| ≤ |x-y| := by
  apply (abs_max_sub_max_le_abs (min x 1) (min y 1) 0).trans
  simpa using abs_min_sub_min_le_max x 1 y 1

noncomputable def base (r : ℝ → ℝ) (x : ℝ) : ℂ := r (clip x) • direction x

theorem base_closed {Q η r} (h : Profile Q η r) : base r 0 = base r 1 := by
  have e : direction 1 = direction 0 := by simpa using direction_periodic 0
  simp [base,clip,h.ends,e]

theorem base_lip {Q η r} (h : Profile Q η r) (hQ : 0 ≤ Q) (hη : η ≤ 1) (x y : ℝ) :
    ‖base r x-base r y‖ ≤ (Q+4*Real.pi)*|x-y| := by
  have lip (a b : ℝ) : |r (clip a)-r (clip b)| ≤ Q*|a-b| := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (clip_lip a b) hQ)
    rcases le_total (clip a) (clip b) with hab | hab
    · rw [abs_sub_comm,abs_sub_comm (clip a),abs_of_nonneg (sub_nonneg.mpr hab)]
      exact h.lip _ (clip_mem _) _ (clip_mem _) hab
    · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
      exact h.lip _ (clip_mem _) _ (clip_mem _) hab
  have eq : base r x-base r y = (r (clip x)-r (clip y)) • direction x +
      r (clip y) • (direction x-direction y) := by simp [base,sub_smul,smul_sub]
  rw [eq]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,direction_unit,mul_one]
  have cap : |r (clip y)| ≤ 2 := by linarith [h.abs_upper (clip_mem y)]
  have e := mul_le_mul cap (direction_lip x y) (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
  linarith only [e,lip x y]

noncomputable def plane (r : ℝ → ℝ) (L : ℝ) (n : ℕ) (t : ℝ) : Endpoints :=
  toPlane (periodicCurve (n+1) L (base r) direction t)

theorem plane_periodic (r : ℝ → ℝ) (L : ℝ) (n : ℕ) : Function.Periodic (plane r L n) 1 :=
  (periodicCurve_periodic (n+1) L (base r) direction).comp toPlane

theorem plane_chart (r : ℝ → ℝ) (L : ℝ) (n : ℕ) :
    toComplex ∘ plane r L n = periodicCurve (n+1) L (base r) direction := rfl

theorem complex_radial (f : ℝ → ℝ) (x : ℝ) :
    toComplex (radial (2*Real.pi) f x) = f x • direction x := by
  apply Complex.ext
  · rw [Complex.smul_re]
    change _ = f x * (direction x).re
    rw [direction,Complex.exp_ofReal_mul_I_re]; rfl
  · rw [Complex.smul_im]
    change _ = f x * (direction x).im
    rw [direction,Complex.exp_ofReal_mul_I_im]; rfl

theorem plane_eq_raw {Q η r} (h : Profile Q η r) (L : ℝ) (n : ℕ)
    {x : ℝ} (hx : x ∈ Icc 0 2) : plane r L n x = perturbed r L n x := by
  have angle : direction (wrap x) = direction x := by
    by_cases hx' : x ≤ 1
    · simp [wrap,hx']
    · simpa [wrap,hx'] using direction_periodic.sub_eq x
  have periodic : plane r L n (wrap x) = plane r L n x := by
    by_cases hx' : x ≤ 1
    · simp [wrap,hx']
    · simpa [wrap,hx'] using (plane_periodic r L n).sub_eq x
  rw [← periodic]
  apply (congrArg toPlane (a₁ := toComplex (plane r L n (wrap x)))
    (a₂ := toComplex (perturbed r L n x)) ?_)
  change periodicCurve (n+1) L (base r) direction (wrap x) =
    toComplex (radial (2*Real.pi) _ x)
  rw [periodicCurve_chart (Nat.succ_pos n) L (base r) direction (base_closed h) (wrap_mem hx),
    complex_radial,lift_eq,add_smul]
  simp [base,clip_eq (wrap_mem hx),angle,radialWave]

/-- Pass the max-norm Lipschitz estimate on [0,2] to the global periodic
curve. For points less than a period apart use the translate beginning in
[0,1]; for larger distances both values have representatives one period apart. -/
theorem periodic_lip {f : ℝ → Endpoints} {K : ℝ} (hK : 0 ≤ K) (per : Function.Periodic f 1)
    (localLip : ∀ a ∈ Icc 0 2, ∀ b ∈ Icc 0 2, a ≤ b → ‖f b - f a‖ ≤ K*(b-a))
    (x y : ℝ) : ‖f x-f y‖ ≤ K*|x-y| := by
  have val (z : ℝ) : f (Int.fract z) = f z := by
    change f (z - (⌊z⌋ : ℝ)) = _
    simpa only [zsmul_eq_mul,mul_one] using per.sub_zsmul_eq (x := z) ⌊z⌋
  have localAbs (a b : ℝ) (ha : a ∈ Icc 0 2) (hb : b ∈ Icc 0 2) : ‖f b-f a‖ ≤ K*|b-a| := by
    rcases le_total a b with hab | hba
    · simpa [abs_of_nonneg (sub_nonneg.mpr hab)] using localLip a ha b hb hab
    · simpa [norm_sub_rev (f b),abs_of_nonpos (sub_nonpos.mpr hba),neg_sub] using localLip b hb a ha hba
  wlog hxy : y ≤ x generalizing x y
  · simpa [norm_sub_rev (f x),abs_sub_comm x] using this y x (le_of_not_ge hxy)
  have hfy : Int.fract y ∈ Icc (0:ℝ) 2 := ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le.trans (by norm_num)⟩
  have hfx : Int.fract x ∈ Icc (0:ℝ) 2 := ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le.trans (by norm_num)⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
  by_cases near : x-y ≤ 1
  · let b := Int.fract y+(x-y)
    have hb : b ∈ Icc 0 2 := ⟨add_nonneg hfy.1 (sub_nonneg.mpr hxy),by dsimp [b]; linarith [Int.fract_lt_one y]⟩
    have hv : f b = f x := by
      have e : b = x - ⌊y⌋ := by change (y - (⌊y⌋ : ℝ)) + (x - y) = _; ring
      rw [e]
      simpa only [zsmul_eq_mul,mul_one] using per.sub_zsmul_eq (x := x) ⌊y⌋
    have raw := localLip _ hfy b hb (by dsimp [b]; linarith)
    simpa [hv,val,b] using raw
  · have raw := localAbs _ _ hfy hfx
    rw [val,val] at raw
    apply raw.trans (mul_le_mul_of_nonneg_left _ hK)
    rw [abs_le]
    constructor <;> linarith [Int.fract_nonneg x,Int.fract_nonneg y,Int.fract_lt_one x,Int.fract_lt_one y]

theorem plane_uniform_lip {Q η r} (h : Profile Q η r) (hQ : 0 ≤ Q) (hη : 0 ≤ η)
    {L : ℝ} (hL : 0 ≤ L) :
    ∃ K ≥ 0, ∀ n x y, ‖plane r L n x-plane r L n y‖ ≤ K*|x-y| := by
  obtain ⟨K,hK,lip⟩ := lifted_uniform_lip (by linarith : 0 ≤ 1+η) hQ hL h.ends
    (fun _ hx => h.abs_upper hx) h.lip
  refine ⟨K,hK,fun n => periodic_lip hK (plane_periodic r L n) ?_⟩
  intro a ha b hb hab
  rw [plane_eq_raw h L n ha,plane_eq_raw h L n hb]
  exact lip n a ha b hb hab

end Marsh.RadiusComplex

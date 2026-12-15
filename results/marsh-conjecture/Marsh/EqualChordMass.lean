import Mathlib

/-!
# Equal microscopic chords on radial graphs

The scalar transverse velocity on an affine piece is analytic. Its zero set
has Lebesgue measure zero, including when a constant multiple of the radial
unit vector has been added to the velocity. All intervals below use ordinary
real parameter length.
-/

namespace Marsh.EqualChordMass

open Set Filter MeasureTheory
open scoped Topology BigOperators ENNReal

/-- Transverse velocity on the affine radius `a*t+b`, including the
additional radial velocity `c`. The functional has coefficients `p,q`. -/
noncomputable def transverse (ω a b c p q t : ℝ) : ℝ :=
  p * ((a+c) * Real.cos (ω*t) - ω*(a*t+b) * Real.sin (ω*t)) +
  q * ((a+c) * Real.sin (ω*t) + ω*(a*t+b) * Real.cos (ω*t))

theorem transverse_analytic (ω a b c p q : ℝ) :
    AnalyticOnNhd ℝ (transverse ω a b c p q) univ := by
  intro x _
  unfold transverse
  fun_prop

/-- Four quarter-turn tests rule out an identically parallel affine radial
velocity. They take place on the analytic continuation of the piece. -/
theorem transverse_not_identically_zero {ω a b c p q : ℝ} (hω : 0 < ω)
    (hr : a ≠ 0 ∨ b ≠ 0) (hu : p ≠ 0 ∨ q ≠ 0) :
    ¬ EqOn (transverse ω a b c p q) 0 univ := by
  intro hz
  have sample (θ : ℝ) :
      p*((a+c)*Real.cos θ-(a*θ+ω*b)*Real.sin θ) +
      q*((a+c)*Real.sin θ+(a*θ+ω*b)*Real.cos θ) = 0 := by
    have h := hz (mem_univ (θ/ω))
    have ht : ω*(θ/ω) = θ := by field_simp
    have hr' : ω*(a*(θ/ω)+b) = a*θ+ω*b := by field_simp
    simpa only [transverse, Pi.zero_apply, ht, hr'] using h
  have e₀ := sample 0
  have e₁ := sample Real.pi
  have e₂ := sample (Real.pi/2)
  have e₃ := sample (-(Real.pi/2))
  simp only [Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi,
    Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two,
    mul_zero, mul_one, zero_add, add_zero, sub_zero] at e₀ e₁ e₂ e₃
  by_cases ha : a = 0
  · have hb : b ≠ 0 := hr.resolve_left (not_not.mpr ha)
    subst a
    simp only [zero_add, zero_mul] at e₀ e₂
    have de : p * (-(ω*b)) + q*c = 0 := by
      linear_combination e₂
    have hdet : 0 < c^2 + (ω*b)^2 :=
      add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (mul_ne_zero hω.ne' hb))
    have hp : p * (c^2 + (ω*b)^2) = 0 := by
      linear_combination c * e₀ - (ω*b) * de
    have hq : q * (c^2 + (ω*b)^2) = 0 := by
      linear_combination (ω*b) * e₀ + c * de
    exact hu.elim (fun h => h ((mul_eq_zero.mp hp).resolve_right hdet.ne'))
      (fun h => h ((mul_eq_zero.mp hq).resolve_right hdet.ne'))
  · have hp : p * a * Real.pi = 0 := by
      linear_combination -e₂ - e₃
    have hq : q * a * Real.pi = 0 := by
      linear_combination -e₁ - e₀
    have imp (z : ℝ) (h : z*a*Real.pi = 0) : z = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right Real.pi_ne_zero)).resolve_right ha
    exact hu.elim (fun h => h (imp p hp)) (fun h => h (imp q hq))

/-- The transverse velocity vanishes only on a null set, for *every*
nonzero direction and each of the shifts `0,+L,-L`. -/
theorem ae_transverse_ne_zero {ω a b c p q : ℝ} (hω : 0 < ω)
    (hr : a ≠ 0 ∨ b ≠ 0) (hu : p ≠ 0 ∨ q ≠ 0) :
    ∀ᵐ t : ℝ, transverse ω a b c p q t ≠ 0 := by
  have h := (transverse_analytic ω a b c p q).eqOn_zero_or_eventually_ne_zero_of_preconnected
    isPreconnected_univ
  have h' := h.resolve_left (transverse_not_identically_zero hω hr hu)
  have hc := ae_restrict_le_codiscreteWithin (μ := (volume : Measure ℝ)) MeasurableSet.univ h'
  rw [Measure.restrict_univ] at hc
  exact hc


/-- The scalar projection of the unit radial vector. -/
noncomputable def unitProjection (ω p q t : ℝ) : ℝ :=
  p * Real.cos (ω*t) + q * Real.sin (ω*t)

theorem abs_unitProjection (ω p q t : ℝ) : |unitProjection ω p q t| ≤ |p| + |q| := by
  unfold unitProjection
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · simpa only [abs_mul, mul_one] using
      mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (ω*t)) (abs_nonneg p)
  · simpa only [abs_mul, mul_one] using
      mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (ω*t)) (abs_nonneg q)

theorem unitProjection_lip (ω p q t s : ℝ) :
    |unitProjection ω p q t - unitProjection ω p q s| ≤ ((|p|+|q|)*|ω|)*|t-s| := by
  have he : unitProjection ω p q t - unitProjection ω p q s =
      p*(Real.cos (ω*t)-Real.cos (ω*s))+q*(Real.sin (ω*t)-Real.sin (ω*s)) := by
    unfold unitProjection; ring
  rw [he]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul]
  have hc := Real.abs_cos_sub_cos_le (ω*t) (ω*s)
  have hs := Real.abs_sin_sub_sin_le (ω*t) (ω*s)
  rw [← mul_sub, abs_mul] at hc hs
  nlinarith only [mul_le_mul_of_nonneg_left hc (abs_nonneg p),
    mul_le_mul_of_nonneg_left hs (abs_nonneg q)]

theorem affine_derivative (ω a b p q x : ℝ) :
    HasDerivAt (fun t => (a*t+b) * unitProjection ω p q t) (transverse ω a b 0 p q x) x := by
  have hθ := (hasDerivAt_id x).const_mul ω
  have hc := ((Real.hasDerivAt_cos (ω*x)).comp x hθ).const_mul p
  have hs := ((Real.hasDerivAt_sin (ω*x)).comp x hθ).const_mul q
  have hr := ((hasDerivAt_id x).const_mul a).add_const b
  convert hr.fun_mul (hc.add hs) using 1
  all_goals simp [unitProjection, transverse]
  ring

theorem transverse_shift (ω a b c p q x : ℝ) :
    transverse ω a b c p q x = transverse ω a b 0 p q x + c*unitProjection ω p q x := by
  unfold transverse unitProjection; ring

/-- On one interval an approximate wave slope `c` adds `c E(x)` to its
average projected velocity, up to the height times the angular Lipschitz
bound and the slope error. This estimate is uniform for every interior x. -/
theorem wave_increment {E : ℝ → ℝ} {a b x gA gB c G K δ : ℝ}
    (hx : x ∈ Icc a b) (ha : |gA| ≤ G) (hb : |gB| ≤ G)
    (hE : ∀ t s, |E t-E s| ≤ K*|t-s|)
    (hfit : |gB-gA-c*(b-a)| ≤ δ*(b-a)) :
    |gB*E b - gA*E a - c*(b-a)*E x| ≤ (G*K+δ*|E x|)*(b-a) := by
  have hl := hE a x
  have hr := hE b x
  rw [abs_of_nonpos (sub_nonpos.mpr hx.1)] at hl
  rw [abs_of_nonneg (sub_nonneg.mpr hx.2)] at hr
  have left := mul_le_mul ha hl (abs_nonneg _) ((abs_nonneg _).trans ha)
  have right := mul_le_mul hb hr (abs_nonneg _) ((abs_nonneg _).trans hb)
  have rem' := mul_le_mul_of_nonneg_right hfit (abs_nonneg (E x))
  calc
    _ = |(gB*(E b-E x) - gA*(E a-E x)) + (gB-gA-c*(b-a))*E x| := by congr 1; ring
    _ ≤ |gB*(E b-E x)| + |gA*(E a-E x)| + |(gB-gA-c*(b-a))*E x| :=
      (abs_add_le ..).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ _ := by simp only [abs_mul]; linarith [left, right, rem']

/-- Finite affine formulas that agree with the radius in a neighborhood of
almost every parameter of the segment. Breakpoints of a finite
piecewise-affine radius satisfy this condition automatically. -/
structure AffinePieces (P : ℝ) (r : ℝ → ℝ) where
  formulas : Finset (ℝ × ℝ)
  nontrivial : ∀ h ∈ formulas, h.1 ≠ 0 ∨ h.2 ≠ 0
  local_eq : ∀ᵐ x : ℝ, x ∈ Icc 0 P →
    ∃ h ∈ formulas, ∀ᶠ y in 𝓝 x, r y = h.1*y+h.2

/-- A finite cover by closed affine pieces supplies the a.e. local formulas,
even if a radius formula is zero away from the part where it is used. -/
noncomputable def AffinePieces.ofClosedCover {P : ℝ} {r : ℝ → ℝ}
    (cells : Finset ((ℝ × ℝ) × (ℝ × ℝ)))
    (cover : ∀ x ∈ Icc 0 P, ∃ J ∈ cells, x ∈ Icc J.1.1 J.1.2)
    (formula : ∀ J ∈ cells, ∀ t ∈ Icc J.1.1 J.1.2, r t = J.2.1*t+J.2.2)
    (positive : ∀ x ∈ Icc 0 P, 0 < r x) : AffinePieces P r := by
  classical
  let S := (cells.image Prod.snd).filter (fun h => h.1 ≠ 0 ∨ h.2 ≠ 0)
  refine ⟨S,fun h hh => (Finset.mem_filter.mp hh).2,?_⟩
  have hn : ∀ᵐ x : ℝ, ∀ J ∈ cells, x ≠ J.1.1 ∧ x ≠ J.1.2 :=
    cells.eventually_all.mpr fun J _ => (volume.ae_ne J.1.1).and (volume.ae_ne J.1.2)
  filter_upwards [hn] with x hn hx
  obtain ⟨J,hJ,hl,hr⟩ := cover x hx
  have eqx := formula J hJ x ⟨hl,hr⟩
  have hnon : J.2.1 ≠ 0 ∨ J.2.2 ≠ 0 := by
    by_contra! h
    simp [h.1,h.2] at eqx
    linarith [positive x hx]
  refine ⟨J.2,Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hJ,hnon⟩,?_⟩
  have hI := Ioo_mem_nhds (hl.lt_of_ne (hn J hJ).1.symm) (hr.lt_of_ne (hn J hJ).2)
  filter_upwards [hI] with t ht
  exact formula J hJ t (Ioo_subset_Icc_self ht)

/-- Finite family of positive-length intervals with disjoint interiors.
Endpoints may be shared. -/
structure Packing (P : ℝ) where
  tiles : Finset (ℝ × ℝ)
  positive : ∀ I ∈ tiles, I.1 < I.2
  within : ∀ I ∈ tiles, 0 ≤ I.1 ∧ I.2 ≤ P
  disjoint : Set.PairwiseDisjoint (tiles : Set (ℝ × ℝ)) (fun I => Ioo I.1 I.2)

namespace Packing

variable {P : ℝ}

def cover (A : Packing P) : Set ℝ := ⋃ I ∈ A.tiles, Ioo I.1 I.2

noncomputable def mass (A : Packing P) : ℝ := ∑ I ∈ A.tiles, (I.2-I.1)

theorem isOpen_cover (A : Packing P) : IsOpen A.cover :=
  isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_Ioo

theorem cover_subset (A : Packing P) : A.cover ⊆ Icc 0 P := by
  rintro x hx
  obtain ⟨I,hi,hl,hr⟩ : ∃ I ∈ A.tiles, x ∈ Ioo I.1 I.2 := by simpa only [cover,Set.mem_iUnion,exists_prop] using hx
  exact ⟨(A.within I hi).1.trans hl.le, hr.le.trans (A.within I hi).2⟩

theorem volume_cover (A : Packing P) : volume.real A.cover = A.mass := by
  rw [cover, measureReal_biUnion_finset A.disjoint (fun _ _ => measurableSet_Ioo)
      (fun _ _ => measure_Ioo_lt_top.ne)]
  · exact Finset.sum_congr rfl fun I hi => Real.volume_real_Ioo_of_le (A.positive I hi).le

/-- If almost every parameter eventually escapes the intervals, their
*total length*, with all interval multiplicities, tends to zero. -/
theorem mass_tendsto_zero {A : ℕ → Packing P}
    (h : ∀ᵐ x : ℝ, ∀ᶠ n in atTop, x ∉ (A n).cover) :
    Tendsto (fun n => (A n).mass) atTop (𝓝 0) := by
  have hm : Tendsto (fun n => volume (A n).cover) atTop (𝓝 (volume (∅ : Set ℝ))) := by
    apply tendsto_measure_of_ae_tendsto_indicator atTop MeasurableSet.empty
      (fun n => (A n).isOpen_cover.measurableSet) measurableSet_Icc measure_Icc_lt_top.ne
      (Eventually.of_forall fun n => (A n).cover_subset)
    simpa using h
  have hh := (ENNReal.continuousAt_toReal (by simp : volume (∅ : Set ℝ) ≠ ∞)).tendsto.comp hm
  simpa [Measure.real, Function.comp_def, ← volume_cover] using hh

theorem mass_nonneg (A : Packing P) : 0 ≤ A.mass :=
  Finset.sum_nonneg fun I hI => sub_nonneg.mpr (A.positive I hI).le

noncomputable def select (A : Packing P) (p : ℝ × ℝ → Prop) : Packing P := by
  classical
  exact {
    tiles := A.tiles.filter p
    positive := fun I hi => A.positive I (Finset.mem_filter.mp hi).1
    within := fun I hi => A.within I (Finset.mem_filter.mp hi).1
    disjoint := fun _ hi _ hj hij =>
      A.disjoint (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 hij
  }

theorem mem_select {A : Packing P} {p : ℝ × ℝ → Prop} {I : ℝ × ℝ} :
    I ∈ (A.select p).tiles ↔ I ∈ A.tiles ∧ p I := by
  classical
  exact Finset.mem_filter

theorem mass_select_add (A : Packing P) (p : ℝ × ℝ → Prop) :
    (A.select p).mass + (A.select (fun I => ¬p I)).mass = A.mass := by
  classical
  simp only [mass,select,Finset.sum_filter,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro I _
  by_cases h : p I <;> simp [h]

/-- Every interval meeting a marked point lies in its two-sided
`M`-neighborhood. Shared interval endpoints cause no multiplicity loss. -/
theorem mass_hit_bound (A : Packing P) (marks : Finset ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hlen : ∀ I ∈ A.tiles, I.2-I.1 ≤ M)
    (hit : ∀ I ∈ A.tiles, ∃ z ∈ marks, z ∈ Icc I.1 I.2) :
    A.mass ≤ 2*M*marks.card := by
  let U z := Ioo (z-M) (z+M)
  have incl : A.cover ⊆ ⋃ z ∈ marks, U z := by
    intro x hx
    obtain ⟨I,hi,hl,hr⟩ : ∃ I ∈ A.tiles, x ∈ Ioo I.1 I.2 := by
      simpa only [cover,Set.mem_iUnion,exists_prop] using hx
    obtain ⟨z,hz,ha,hb⟩ := hit I hi
    simp only [Set.mem_iUnion,exists_prop]
    exact ⟨z,hz,by dsimp [U]; constructor <;> linarith [hlen I hi]⟩
  have hfin : volume (⋃ z ∈ marks, U z) ≠ ∞ :=
    (measure_biUnion_lt_top marks.finite_toSet (fun _ _ => measure_Ioo_lt_top)).ne
  rw [← A.volume_cover]
  refine (measureReal_mono incl hfin).trans ((measureReal_biUnion_finset_le marks U).trans ?_)
  have heq (z : ℝ) : volume.real (U z) = 2*M := by
    change volume.real (Ioo (z-M) (z+M)) = _
    rw [Real.volume_real_Ioo_of_le (by linarith)]; ring
  simp_rw [heq]
  simp [mul_comm]

end Packing

private theorem dist_le_length {a b x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    dist y x ≤ b-a := by
  rw [Real.dist_eq, abs_le]
  exact ⟨by linarith [hx.2,hy.1], by linarith [hx.1,hy.2]⟩

/-- Quantitative rank-one secant comparison on an affine piece of the
base radius. The mean-value point is shared by the unperturbed secant and
the finite candidate velocity field. -/
private theorem nearby_transverse {ω a b p q c gA gB G δ err l h : ℝ}
    (hlh : l < h) (hG₁ : |gA| ≤ G) (hG₂ : |gB| ≤ G) (hδ : 0 ≤ δ)
    (hfit : |gB-gA-c*(h-l)| ≤ δ*(h-l))
    (hc : |(a*h+b+gB)*unitProjection ω p q h -
      (a*l+b+gA)*unitProjection ω p q l| ≤ err*(h-l)) :
    ∃ y ∈ Ioo l h, |transverse ω a b c p q y| ≤
      err+G*((|p|+|q|)*|ω|)+δ*(|p|+|q|) := by
  let F t := (a*t+b)*unitProjection ω p q t
  obtain ⟨y,hy,hd⟩ := exists_hasDerivAt_eq_slope F (transverse ω a b 0 p q) hlh
    (fun t _ => (affine_derivative ω a b p q t).continuousAt.continuousWithinAt)
    (fun t _ => affine_derivative ω a b p q t)
  have hd' := (eq_div_iff (sub_ne_zero.mpr hlh.ne')).mp hd
  have hw := wave_increment (Ioo_subset_Icc_self hy) hG₁ hG₂ (unitProjection_lip ω p q) hfit
  have hd'' : transverse ω a b c p q y*(h-l) =
      ((a*h+b+gB)*unitProjection ω p q h - (a*l+b+gA)*unitProjection ω p q l) -
      (gB*unitProjection ω p q h - gA*unitProjection ω p q l -
       c*(h-l)*unitProjection ω p q y) := by
    rw [transverse_shift]; dsimp [F] at hd'; linear_combination hd'
  refine ⟨y,hy,(le_of_mul_le_mul_right ?_ (sub_pos.mpr hlh))⟩
  calc
    _ = |transverse ω a b c p q y*(h-l)| := by rw [abs_mul,abs_of_pos (sub_pos.mpr hlh)]
    _ ≤ |(a*h+b+gB)*unitProjection ω p q h - (a*l+b+gA)*unitProjection ω p q l| +
        |gB*unitProjection ω p q h - gA*unitProjection ω p q l - c*(h-l)*unitProjection ω p q y| := by
      rw [hd'']; exact abs_sub _ _
    _ ≤ _ := by
      have hC := mul_le_mul_of_nonneg_left (abs_unitProjection ω p q y) hδ
      have hs := mul_le_mul_of_nonneg_right hC (sub_nonneg.mpr hlh.le)
      nlinarith only [hc,hw,hs]

/-- Uniformly short, interior-disjoint radial secants lose all their
parameter mass if their transverse projections are small relative to their
length and every wave increment has one of finitely many asymptotic slopes.
Both the wave and the family of intervals can vary with n. -/
theorem packing_of_transverse_secants {P ω p q : ℝ} {r : ℝ → ℝ}
    (pieces : AffinePieces P r) (hω : 0 < ω) (hu : p ≠ 0 ∨ q ≠ 0)
    (C : Finset ℝ) (A : ℕ → Packing P) (g : ℕ → ℝ → ℝ)
    (M G δ err : ℕ → ℝ)
    (hM : Tendsto M atTop (𝓝 0)) (hG : Tendsto G atTop (𝓝 0))
    (hδ : Tendsto δ atTop (𝓝 0)) (he : Tendsto err atTop (𝓝 0))
    (hδ₀ : ∀ n, 0 ≤ δ n)
    (hlen : ∀ n I, I ∈ (A n).tiles → I.2-I.1 ≤ M n)
    (hamp : ∀ n t, t ∈ Icc 0 P → |g n t| ≤ G n)
    (hfit : ∀ n I, I ∈ (A n).tiles → ∃ c ∈ C,
      |g n I.2-g n I.1-c*(I.2-I.1)| ≤ δ n*(I.2-I.1))
    (hch : ∀ n I, I ∈ (A n).tiles →
      |(r I.2+g n I.2)*unitProjection ω p q I.2 -
       (r I.1+g n I.1)*unitProjection ω p q I.1| ≤ err n*(I.2-I.1)) :
    Tendsto (fun n => (A n).mass) atTop (𝓝 0) := by
  apply Packing.mass_tendsto_zero
  have nonzero : ∀ᵐ x : ℝ, ∀ h ∈ pieces.formulas, ∀ c ∈ C,
      transverse ω h.1 h.2 c p q x ≠ 0 :=
    pieces.formulas.eventually_all.mpr fun h hh =>
      C.eventually_all.mpr fun c _ => ae_transverse_ne_zero hω (pieces.nontrivial h hh) hu
  filter_upwards [pieces.local_eq,nonzero] with x hpiece hnz
  by_cases hx : x ∈ Icc 0 P
  · obtain ⟨h,hh,heq⟩ := hpiece hx
    obtain ⟨ρ,hρ,hr⟩ := Metric.eventually_nhds_iff.mp heq
    let B n := err n + G n*((|p|+|q|)*|ω|) + δ n*(|p|+|q|)
    have hB : Tendsto B atTop (𝓝 0) := by
      simpa [B] using (he.add (hG.mul_const ((|p|+|q|)*|ω|))).add (hδ.mul_const (|p|+|q|))
    have separate (c : ℝ) (hc : c ∈ C) : ∀ᶠ n in atTop, ∀ y, dist y x ≤ M n →
        B n < |transverse ω h.1 h.2 c p q y| := by
      let d := |transverse ω h.1 h.2 c p q x| / 2
      have hv := abs_pos.mpr (hnz h hh c hc)
      have hd : 0 < d := half_pos hv
      have hv' := ((transverse_analytic ω h.1 h.2 c p q x (mem_univ _)).continuousAt.abs).tendsto
      obtain ⟨s,hs,hv''⟩ := Metric.eventually_nhds_iff.mp
        (hv'.eventually_const_lt (show d < _ from half_lt_self hv))
      filter_upwards [hM.eventually_lt_const hs,hB.eventually_lt_const hd] with n hn hm
      exact fun y hy => hm.trans (hv'' (hy.trans_lt hn))
    filter_upwards [C.eventually_all.mpr separate,hM.eventually_lt_const hρ] with n hn hnρ
    intro hc
    obtain ⟨I,hi,hl,hu'⟩ : ∃ I ∈ (A n).tiles, x ∈ Ioo I.1 I.2 := by
      simpa only [Packing.cover,Set.mem_iUnion,exists_prop] using hc
    have xi : x ∈ Icc I.1 I.2 := ⟨hl.le,hu'.le⟩
    have hlo := (A n).positive I hi
    have hw := (A n).within I hi
    have bound (y : ℝ) (hy : y ∈ Icc I.1 I.2) :=
      (dist_le_length xi hy).trans (hlen n I hi)
    have hleft : I.1 ∈ Icc I.1 I.2 := ⟨le_rfl,hlo.le⟩
    have hright : I.2 ∈ Icc I.1 I.2 := ⟨hlo.le,le_rfl⟩
    have ch := hch n I hi
    rw [hr ((bound _ hright).trans_lt hnρ),hr ((bound _ hleft).trans_lt hnρ)] at ch
    obtain ⟨c,hc',fit⟩ := hfit n I hi
    obtain ⟨y,hy,hy'⟩ := nearby_transverse hlo (hamp n _ ⟨hw.1,hlo.le.trans hw.2⟩)
      (hamp n _ ⟨hw.1.trans hlo.le,hw.2⟩) (hδ₀ n) fit ch
    exact (hn c hc' y (bound y (Ioo_subset_Icc_self hy))).not_ge hy'
  · exact Eventually.of_forall fun n h => hx ((A n).cover_subset h)

/-- Radial graph in the max-normed coordinate plane. -/
noncomputable def radial (ω : ℝ) (r : ℝ → ℝ) (t : ℝ) : ℝ × ℝ :=
  (r t*Real.cos (ω*t),r t*Real.sin (ω*t))

def projection (p q : ℝ) (z : ℝ × ℝ) : ℝ := p*z.1+q*z.2

theorem projection_bound (p q : ℝ) (z : ℝ × ℝ) :
    |projection p q z| ≤ (|p|+|q|)*‖z‖ := by
  unfold projection
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg p))
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg q))

theorem projection_radial_chord (ω p q : ℝ) (r : ℝ → ℝ) (a b : ℝ) :
    projection p q (radial ω r b - radial ω r a) =
      r b*unitProjection ω p q b - r a*unitProjection ω p q a := by
  simp [projection,radial,unitProjection]; ring

/-- A radius bound and a scalar Lipschitz bound give an explicit upper
bound for the corresponding chord in the coordinate plane. -/
theorem radial_chord_upper {r : ℝ → ℝ} {a b ω U V : ℝ} (hab : a ≤ b)
    (hU : |r a| ≤ U) (hV : |r b-r a| ≤ V*(b-a)) :
    ‖radial ω r b-radial ω r a‖ ≤ (V+U*|ω|)*(b-a) := by
  have bound (F : ℝ → ℝ) (hF : ∀ t, |F t| ≤ 1) (lip : ∀ x y, |F x-F y| ≤ |x-y|) :
      |r b*F (ω*b)-r a*F (ω*a)| ≤ (V+U*|ω|)*(b-a) := by
    have hz : r b*F (ω*b)-r a*F (ω*a) =
        (r b-r a)*F (ω*b)+r a*(F (ω*b)-F (ω*a)) := by ring
    have he := lip (ω*b) (ω*a)
    rw [← mul_sub,abs_mul,abs_of_nonneg (sub_nonneg.mpr hab)] at he
    have ha := mul_le_mul hV (hF (ω*b)) (abs_nonneg _) ((abs_nonneg _).trans hV)
    have hb := mul_le_mul hU he (abs_nonneg _) ((abs_nonneg _).trans hU)
    rw [hz]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul]
    nlinarith only [ha,hb]
  exact max_le (bound _ Real.abs_cos_le_one Real.abs_cos_sub_cos_le)
    (bound _ Real.abs_sin_le_one Real.abs_sin_sub_sin_le)

/-- The projection on the tangent at the middle angle sees both endpoint
radii with a plus sign. This works for discontinuous radii as well. -/
theorem radial_chord_lower {ω a b : ℝ} {r : ℝ → ℝ} (hω : 0 < ω)
    (hab : a ≤ b) (hshort : ω*(b-a) ≤ Real.pi) (ha : 1 ≤ r a) (hb : 1 ≤ r b) :
    (ω/Real.pi)*(b-a) ≤ ‖radial ω r b-radial ω r a‖ := by
  let m := ω*((a+b)/2)
  let k := ω*(b-a)/2
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hsmall : k ≤ Real.pi / 2 := by dsimp [k]; linarith
  have hs := Real.mul_le_sin hk hsmall
  have hs₀ : 0 ≤ Real.sin k := (mul_nonneg (by positivity) hk).trans hs
  have htest (t : ℝ) :
      unitProjection ω (-Real.sin m) (Real.cos m) t = Real.sin (ω*t-m) := by
    unfold unitProjection; rw [Real.sin_sub]; ring
  have hm₁ : ω*b-m = k := by dsimp [m,k]; ring
  have hm₀ : ω*a-m = -k := by dsimp [m,k]; ring
  have h := projection_bound (-Real.sin m) (Real.cos m) (radial ω r b-radial ω r a)
  rw [projection_radial_chord,htest,htest,hm₁,hm₀,Real.sin_neg] at h
  have hu : |-Real.sin m|+|Real.cos m| ≤ 2 := by
    rw [abs_neg]; linarith [Real.abs_sin_le_one m,Real.abs_cos_le_one m]
  have hn := mul_le_mul_of_nonneg_right hu (norm_nonneg (radial ω r b-radial ω r a))
  have hk' : (2/Real.pi)*k = (ω/Real.pi)*(b-a) := by dsimp [k]; ring
  rw [hk'] at hs
  nlinarith only [hs,(le_abs_self (r b*Real.sin k - r a*(-Real.sin k))).trans (h.trans hn),
    mul_le_mul_of_nonneg_right ha hs₀,mul_le_mul_of_nonneg_right hb hs₀]

/-- Project an almost common chord to the annihilator of a limiting unit
direction. The bound uses the max norm, including for the direction error. -/
theorem normal_error {z v u : ℝ × ℝ} {d e : ℝ}
    (hd : 0 ≤ d) (h : ‖z - d • v‖ ≤ e) :
    |projection (-u.2) u.1 z| ≤ (|u.1|+|u.2|)*(e+d*‖v-u‖) := by
  have hz : z - d • u = (z-d•v) + d • (v-u) := by module
  have he : projection (-u.2) u.1 z = projection (-u.2) u.1 (z-d • u) := by
    simp [projection]; ring
  rw [he]
  refine (projection_bound ..).trans ?_
  rw [abs_neg,add_comm |u.2|,hz]
  apply mul_le_mul_of_nonneg_left _ (add_nonneg (abs_nonneg _) (abs_nonneg _))
  refine (norm_add_le ..).trans (add_le_add h ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hd]

/-- Approximate common vector displacements, with moving direction. The
two length estimates and the finite list of candidate wave slopes are
separate geometric inputs. -/
theorem packing_of_approximate_chords {P ω K : ℝ} {r : ℝ → ℝ}
    (pieces : AffinePieces P r) (hω : 0 < ω)
    (C : Finset ℝ) (A : ℕ → Packing P) (g : ℕ → ℝ → ℝ)
    (v : ℕ → ℝ × ℝ) (M G δ e : ℕ → ℝ)
    (hM : Tendsto M atTop (𝓝 0)) (hG : Tendsto G atTop (𝓝 0))
    (hδ : Tendsto δ atTop (𝓝 0)) (he : Tendsto e atTop (𝓝 0))
    (hδ₀ : ∀ n, 0 ≤ δ n) (he₀ : ∀ n, 0 ≤ e n) (hv₀ : ∀ n, v n ≠ 0)
    (hlen : ∀ n I, I ∈ (A n).tiles → I.2-I.1 ≤ M n)
    (hscale : ∀ n I, I ∈ (A n).tiles → ‖v n‖ ≤ K*(I.2-I.1))
    (hamp : ∀ n t, t ∈ Icc 0 P → |g n t| ≤ G n)
    (hfit : ∀ n I, I ∈ (A n).tiles → ∃ c ∈ C,
      |g n I.2-g n I.1-c*(I.2-I.1)| ≤ δ n*(I.2-I.1))
    (hch : ∀ n I, I ∈ (A n).tiles →
      ‖(radial ω (fun t => r t+g n t) I.2 - radial ω (fun t => r t+g n t) I.1) - v n‖ ≤
        e n*‖v n‖) :
    Tendsto (fun n => (A n).mass) atTop (𝓝 0) := by
  let dir n := ‖v n‖⁻¹ • v n
  have hnorm (n : ℕ) : ‖dir n‖ = 1 := by
    simp [dir,norm_smul,norm_ne_zero_iff.mpr (hv₀ n)]
  have hmul (n : ℕ) : ‖v n‖ • dir n = v n := by
    simp [dir,smul_smul,norm_ne_zero_iff.mpr (hv₀ n)]
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨u,hus,ms,hms,hd⟩ := (isCompact_sphere (0 : ℝ × ℝ) 1).tendsto_subseq
    (x := fun n => dir (ns n)) (fun n => by simpa only [Metric.mem_sphere,dist_zero_right] using hnorm (ns n))
  let σ := ns ∘ ms
  have hσ : Tendsto σ atTop atTop := hns.comp hms.tendsto_atTop
  have hu : ‖u‖ = 1 := by simpa using hus
  have hnon : -u.2 ≠ 0 ∨ u.1 ≠ 0 := by
    by_contra! hz
    have : u = 0 := Prod.ext hz.2 (neg_eq_zero.mp hz.1)
    simp [this] at hu
  have hdiff : Tendsto (fun n => ‖dir (σ n)-u‖) atTop (𝓝 0) := by
    simpa [σ, Function.comp_def] using (hd.sub_const u).norm
  let D := |u.1|+|u.2|
  let err n := D * ((e (σ n)+‖dir (σ n)-u‖)*K)
  have herr : Tendsto err atTop (𝓝 0) := by
    simpa [err] using (((he.comp hσ).add hdiff).mul_const K).const_mul D
  refine ⟨ms,packing_of_transverse_secants pieces hω hnon C (A ∘ σ) (g ∘ σ)
    (M ∘ σ) (G ∘ σ) (δ ∘ σ) err (hM.comp hσ) (hG.comp hσ) (hδ.comp hσ) herr
    (fun n => hδ₀ (σ n)) (fun n => hlen (σ n)) (fun n => hamp (σ n))
    (fun n => hfit (σ n)) ?_⟩
  intro n I hi
  let m := σ n
  let z := radial ω (fun t => r t+g m t) I.2 - radial ω (fun t => r t+g m t) I.1
  have hz : ‖z-‖v m‖ • dir m‖ ≤ e m*‖v m‖ := by rw [hmul]; exact hch m I hi
  have h := normal_error (u := u) (norm_nonneg _) hz
  rw [show projection (-u.2) u.1 z = _ from projection_radial_chord ..] at h
  apply h.trans
  change D * _ ≤ D * ((e m + ‖dir m-u‖)*K)*(I.2-I.1)
  have bound := mul_le_mul_of_nonneg_left (hscale m I hi)
    (add_nonneg (he₀ m) (norm_nonneg (dir m-u)))
  have hD : 0 ≤ D := add_nonneg (abs_nonneg _) (abs_nonneg _)
  nlinarith only [mul_le_mul_of_nonneg_left bound hD]

/-- Convert a relative chord error into uniform upper and lower bounds
for the corresponding short parameter interval. -/
theorem radial_chord_lengths {r : ℝ → ℝ} {ω a b e K : ℝ} {v : ℝ × ℝ}
    (hω : 0 < ω) (hab : a ≤ b) (hs : ω*(b-a) ≤ Real.pi)
    (ha : 1 ≤ r a) (hb : 1 ≤ r b) (he : e ≤ 1/2)
    (hlip : ‖radial ω r b-radial ω r a‖ ≤ K*(b-a))
    (h : ‖(radial ω r b-radial ω r a)-v‖ ≤ e*‖v‖) :
    b-a ≤ (2*Real.pi/ω)*‖v‖ ∧ ‖v‖ ≤ (2*K)*(b-a) := by
  let z := radial ω r b - radial ω r a
  have hr := radial_chord_lower hω hab hs ha hb
  change (ω/Real.pi)*(b-a) ≤ ‖z‖ at hr
  change ‖z-v‖ ≤ e*‖v‖ at h
  change ‖z‖ ≤ K*(b-a) at hlip
  have h' := h.trans (mul_le_mul_of_nonneg_right he (norm_nonneg v))
  have hz : ‖z‖ ≤ ‖z-v‖+‖v‖ := by simpa using norm_add_le (z-v) v
  have hv : ‖v‖ ≤ ‖z‖+‖z-v‖ := by simpa using norm_sub_le z (z-v)
  constructor
  · have H : (ω/Real.pi)*(b-a) ≤ 2*‖v‖ := by linarith [norm_nonneg v]
    have Q := mul_le_mul_of_nonneg_left H (div_pos Real.pi_pos hω).le
    convert Q using 1 <;> field_simp
  · linarith

/-- Almost equal microscopic vector chords on a fixed piecewise-affine
positive radial graph occupy vanishing total parameter length. A relative
error bounded by `1/2` suffices once it tends to zero. -/
theorem fixed_radial_packing {P ω K : ℝ} {r : ℝ → ℝ}
    (pieces : AffinePieces P r) (hω : 0 < ω)
    (positive : ∀ t ∈ Icc 0 P, 1 ≤ r t)
    (lip : ∀ a ∈ Icc 0 P, ∀ b ∈ Icc 0 P, a ≤ b → ‖radial ω r b-radial ω r a‖ ≤ K*(b-a))
    (A : ℕ → Packing P) (v : ℕ → ℝ × ℝ) (e : ℕ → ℝ)
    (hv : Tendsto v atTop (𝓝 0)) (hn : ∀ n, v n ≠ 0)
    (he : Tendsto e atTop (𝓝 0)) (he₀ : ∀ n, 0 ≤ e n) (he' : ∀ n, e n ≤ 1/2)
    (hshort : ∀ n I, I ∈ (A n).tiles → ω*(I.2-I.1) ≤ Real.pi)
    (hch : ∀ n I, I ∈ (A n).tiles → ‖(radial ω r I.2-radial ω r I.1)-v n‖ ≤ e n*‖v n‖) :
    Tendsto (fun n => (A n).mass) atTop (𝓝 0) := by
  have lengths (n) (I : ℝ × ℝ) (hi : I ∈ (A n).tiles) := by
    have hw := (A n).within I hi
    have hb := ((A n).positive I hi).le
    have h₁ : I.1 ∈ Icc 0 P := ⟨hw.1,hb.trans hw.2⟩
    have h₂ : I.2 ∈ Icc 0 P := ⟨hw.1.trans hb,hw.2⟩
    exact radial_chord_lengths hω hb (hshort n I hi) (positive _ h₁) (positive _ h₂)
      (he' n) (lip _ h₁ _ h₂ hb) (hch n I hi)
  apply packing_of_approximate_chords (K := 2*K) pieces hω {0} A (fun _ _ => 0) v
    (fun n => (2*Real.pi/ω)*‖v n‖) (fun _ => 0) (fun _ => 0) e
    (by simpa using hv.norm.const_mul (2*Real.pi/ω)) tendsto_const_nhds tendsto_const_nhds he
    (fun _ => le_rfl) he₀ hn (fun n I hi => (lengths n I hi).1) (fun n I hi => (lengths n I hi).2)
    (by simp) (by simp)
  simpa using hch

/-- A finite collection of intervals covering the parameter segment,
together with the triangular tent function they define on their cells. -/
structure TentMesh (P : ℝ) where
  cells : Finset (ℝ × ℝ)
  wave : ℝ → ℝ
  contains : ∀ t ∈ Icc 0 P, ∃ J ∈ cells, t ∈ Icc J.1 J.2
  tent : ∀ J ∈ cells, ∀ t ∈ Icc J.1 J.2, wave t = min (t-J.1) (J.2-t)

namespace TentMesh

variable {P : ℝ}

noncomputable def large (Z : TentMesh P) (s : ℝ) : Finset (ℝ × ℝ) :=
  Z.cells.filter fun J => s ≤ J.2-J.1

noncomputable def marks (Z : TentMesh P) (s : ℝ) : Finset ℝ :=
  (Z.large s).image Prod.fst ∪ (Z.large s).image Prod.snd ∪
    (Z.large s).image (fun J => (J.1+J.2)/2)

theorem card_marks (Z : TentMesh P) (s : ℝ) : (Z.marks s).card ≤ 3*(Z.large s).card := by
  unfold marks
  have r := Finset.card_union_le ((Z.large s).image Prod.fst) ((Z.large s).image Prod.snd)
  have l := Finset.card_union_le
    ((Z.large s).image Prod.fst ∪ (Z.large s).image Prod.snd)
    ((Z.large s).image (fun J => (J.1+J.2)/2))
  have ha : ((Z.large s).image Prod.fst).card ≤ (Z.large s).card := Finset.card_image_le
  have hb : ((Z.large s).image Prod.snd).card ≤ (Z.large s).card := Finset.card_image_le
  have hm : ((Z.large s).image (fun J => (J.1+J.2)/2)).card ≤ (Z.large s).card := Finset.card_image_le
  omega

theorem nonneg (Z : TentMesh P) {t : ℝ} (ht : t ∈ Icc 0 P) : 0 ≤ Z.wave t := by
  obtain ⟨J,hJ,hl,hr⟩ := Z.contains t ht
  rw [Z.tent J hJ t ⟨hl,hr⟩]
  exact le_min (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)

private theorem arm_slope (Z : TentMesh P) {J : ℝ × ℝ} {s a b x : ℝ}
    (hJ : J ∈ Z.large s) (hx : x ∈ Icc a b) (hxJ : x ∈ Icc J.1 J.2)
    (free : ∀ z ∈ Z.marks s, z ∉ Icc a b) :
    Z.wave b - Z.wave a = b-a ∨ Z.wave b - Z.wave a = -(b-a) := by
  have hm₁ : J.1 ∈ Z.marks s := Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hJ))
  have hm₂ : J.2 ∈ Z.marks s := Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hJ))
  have hm₃ : (J.1+J.2)/2 ∈ Z.marks s := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hJ)
  have h₁ : J.1 < a := lt_of_not_ge fun h => free _ hm₁ ⟨h,hxJ.1.trans hx.2⟩
  have h₂ : b < J.2 := lt_of_not_ge fun h => free _ hm₂ ⟨hx.1.trans hxJ.2,h⟩
  have hab := hx.1.trans hx.2
  have hcell := (Finset.mem_filter.mp hJ).1
  rw [Z.tent J hcell a ⟨h₁.le,hab.trans h₂.le⟩,Z.tent J hcell b ⟨h₁.le.trans hab,h₂.le⟩]
  by_cases hm : a ≤ (J.1+J.2)/2
  · have : b < (J.1+J.2)/2 := lt_of_not_ge fun h => free _ hm₃ ⟨hm,h⟩
    left
    rw [min_eq_left (by linarith),min_eq_left (by linarith)]
    ring
  · right
    rw [min_eq_right (by linarith),min_eq_right (by linarith)]
    ring

/-- Away from all endpoints and midpoints of large cells, a secant lies
on one arm or has two low endpoint heights. -/
theorem slope_cases (Z : TentMesh P) {s a b : ℝ} (ha : a ∈ Icc 0 P)
    (hb : b ∈ Icc 0 P) (hab : a ≤ b) (free : ∀ z ∈ Z.marks s, z ∉ Icc a b) :
    |Z.wave b-Z.wave a| ≤ s ∨ Z.wave b-Z.wave a = b-a ∨ Z.wave b-Z.wave a = -(b-a) := by
  have high (x : ℝ) (hx : x ∈ Icc a b) (hxP : x ∈ Icc 0 P) (hx' : s < Z.wave x) :
      Z.wave b - Z.wave a = b-a ∨ Z.wave b - Z.wave a = -(b-a) := by
    obtain ⟨J,hJ,hxJ⟩ := Z.contains x hxP
    have hw := Z.tent J hJ x hxJ
    have hj : J ∈ Z.large s := Finset.mem_filter.mpr ⟨hJ,by
      rw [hw] at hx'
      exact hx'.le.trans ((min_le_left ..).trans (sub_le_sub_right hxJ.2 J.1))⟩
    exact Z.arm_slope hj hx hxJ free
  by_cases h₁ : s < Z.wave a
  · exact Or.inr (high a ⟨le_rfl,hab⟩ ha h₁)
  by_cases h₂ : s < Z.wave b
  · exact Or.inr (high b ⟨hab,le_rfl⟩ hb h₂)
  left
  exact abs_le.mpr ⟨by linarith [Z.nonneg hb],by linarith [Z.nonneg ha]⟩

theorem wave_lip (Z : TentMesh P) {a b : ℝ} (ha : a ∈ Icc 0 P) (hb : b ∈ Icc 0 P)
    (hab : a ≤ b) : |Z.wave b-Z.wave a| ≤ b-a := by
  have same (J : ℝ × ℝ) (hJ : J ∈ Z.cells) (haJ : a ∈ Icc J.1 J.2) (hbJ : b ∈ Icc J.1 J.2) :
      |Z.wave b-Z.wave a| ≤ b-a := by
    rw [Z.tent J hJ a haJ,Z.tent J hJ b hbJ]
    apply (abs_min_sub_min_le_max ..).trans
    rw [max_le_iff,abs_le,abs_le]
    constructor <;> constructor <;> linarith
  obtain ⟨J,hJ,haJ⟩ := Z.contains a ha
  obtain ⟨K,hK,hbK⟩ := Z.contains b hb
  by_cases h : b ≤ J.2
  · exact same J hJ haJ ⟨haJ.1.trans hab,h⟩
  by_cases h' : K.1 ≤ a
  · exact same K hK ⟨h',hab.trans hbK.2⟩ hbK
  have h₁ := (Z.tent J hJ a haJ).le.trans (min_le_right ..)
  have h₂ := (Z.tent K hK b hbK).le.trans (min_le_left ..)
  exact abs_le.mpr ⟨by linarith [Z.nonneg hb],by linarith [Z.nonneg ha]⟩

/-- The weak cell count controls the maximum tent height as well. -/
theorem wave_le_of_weak (Z : TentMesh P) {W t : ℝ} (hW : 0 ≤ W)
    (weak : ∀ s > 0, s*(Z.large s).card ≤ W) (ht : t ∈ Icc 0 P) : Z.wave t ≤ W := by
  obtain ⟨J,hJ,hl,hr⟩ := Z.contains t ht
  have hw : Z.wave t ≤ J.2-J.1 :=
    (Z.tent J hJ t ⟨hl,hr⟩).le.trans ((min_le_left ..).trans (sub_le_sub_right hr _))
  by_cases h : 0 < J.2-J.1
  · have hj : J ∈ Z.large (J.2-J.1) := Finset.mem_filter.mpr ⟨hJ,le_rfl⟩
    have hn : 1 ≤ ((Z.large (J.2-J.1)).card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨J,hj⟩
    have hm := mul_le_mul_of_nonneg_left hn h.le
    simpa using hw.trans ((by simpa using hm : J.2-J.1 ≤ (J.2-J.1)*(Z.large (J.2-J.1)).card).trans
      (weak _ h))
  · exact hw.trans ((le_of_not_gt h).trans hW)

end TentMesh

/-- A common Lipschitz bound for all perturbed curves follows from the
scalar bounds on the base radius and the weak mesh bounds. -/
theorem uniform_tent_chord_upper {P ω L U V : ℝ} {r : ℝ → ℝ}
    (hL : 0 ≤ L) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (radBound : ∀ x ∈ Icc 0 P, |r x| ≤ U)
    (radLip : ∀ a ∈ Icc 0 P, ∀ b ∈ Icc 0 P, a ≤ b → |r b-r a| ≤ V*(b-a))
    (Z : ℕ → TentMesh P) (W : ℕ → ℝ)
    (hW : Tendsto W atTop (𝓝 0)) (hW₀ : ∀ n, 0 ≤ W n)
    (weak : ∀ n s, 0 < s → s*((Z n).large s).card ≤ W n) :
    ∃ K ≥ 0, ∀ n a, a ∈ Icc 0 P → ∀ b, b ∈ Icc 0 P → a ≤ b →
      ‖radial ω (fun t => r t+L*(Z n).wave t) b - radial ω (fun t => r t+L*(Z n).wave t) a‖ ≤
        K*(b-a) := by
  obtain ⟨H,hH⟩ := hW.bddAbove_range
  have HH (n) : W n ≤ H := hH (mem_range_self n)
  have hH₀ := (hW₀ 0).trans (HH 0)
  refine ⟨(V+L)+(U+L*H)*|ω|,by positivity,?_⟩
  intro n a ha b hb hab
  apply radial_chord_upper hab
  · refine (abs_add_le ..).trans (add_le_add (radBound a ha) ?_)
    rw [abs_mul,abs_of_nonneg hL,abs_of_nonneg ((Z n).nonneg ha)]
    exact mul_le_mul_of_nonneg_left (((Z n).wave_le_of_weak (hW₀ n) (weak n) ha).trans (HH n)) hL
  · have heq : r b+L*(Z n).wave b-(r a+L*(Z n).wave a) =
        (r b-r a) + L*((Z n).wave b-(Z n).wave a) := by ring
    rw [heq,add_mul]
    refine (abs_add_le ..).trans (add_le_add (radLip _ ha _ hb hab) ?_)
    rw [abs_mul,abs_of_nonneg hL]
    exact mul_le_mul_of_nonneg_left ((Z n).wave_lip ha hb hab) hL

/-- Equal (or uniformly relatively close) short chords on varying triangular
radial perturbations occupy vanishing parameter mass if the largest value of
`s * (number of cells of width at least s)` tends to zero. The upper Lipschitz
bound here is needed only on the chords that actually occur. -/
theorem tent_packing {P ω K L : ℝ} {r : ℝ → ℝ}
    (pieces : AffinePieces P r) (hω : 0 < ω) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (positive : ∀ t ∈ Icc 0 P, 1 ≤ r t) (Z : ℕ → TentMesh P)
    (W : ℕ → ℝ) (hW : Tendsto W atTop (𝓝 0)) (hW₀ : ∀ n, 0 < W n)
    (weak : ∀ n s, 0 < s → s*((Z n).large s).card ≤ W n)
    (A : ℕ → Packing P) (v : ℕ → ℝ × ℝ) (e : ℕ → ℝ)
    (hv : Tendsto v atTop (𝓝 0)) (hn : ∀ n, v n ≠ 0)
    (he : Tendsto e atTop (𝓝 0)) (he₀ : ∀ n, 0 ≤ e n) (he' : ∀ n, e n ≤ 1/2)
    (hshort : ∀ n I, I ∈ (A n).tiles → ω*(I.2-I.1) ≤ Real.pi)
    (lip : ∀ n I, I ∈ (A n).tiles →
      ‖radial ω (fun t => r t+L*(Z n).wave t) I.2 - radial ω (fun t => r t+L*(Z n).wave t) I.1‖ ≤
        K*(I.2-I.1))
    (hch : ∀ n I, I ∈ (A n).tiles →
      ‖(radial ω (fun t => r t+L*(Z n).wave t) I.2 - radial ω (fun t => r t+L*(Z n).wave t) I.1)-v n‖ ≤
        e n*‖v n‖) :
    Tendsto (fun n => (A n).mass) atTop (𝓝 0) := by
  classical
  let d n := ‖v n‖
  let ε n := Real.sqrt (W n)
  let s n := ε n*d n
  let g n t := L*(Z n).wave t
  let B := 2*Real.pi/ω
  let good n (I : ℝ × ℝ) := ∀ z ∈ (Z n).marks (s n), z ∉ Icc I.1 I.2
  let G n := (A n).select (good n)
  let H n := (A n).select (fun I => ¬good n I)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hd n : 0 < d n := norm_pos_iff.mpr (hn n)
  have hε n : 0 < ε n := Real.sqrt_pos.mpr (hW₀ n)
  have hs n : 0 < s n := mul_pos (hε n) (hd n)
  have hε' : Tendsto ε atTop (𝓝 0) := by simpa [ε,Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hW
  have hd' : Tendsto d atTop (𝓝 0) := by simpa [d] using hv.norm
  have gpos (n t) (ht : t ∈ Icc 0 P) : 0 ≤ g n t := mul_nonneg hL ((Z n).nonneg ht)
  have hamp (n t) (ht : t ∈ Icc 0 P) : |g n t| ≤ L*W n := by
    rw [abs_of_nonneg (gpos n t ht)]
    exact mul_le_mul_of_nonneg_left ((Z n).wave_le_of_weak (hW₀ n).le (weak n) ht) hL
  have lengths (n) (I : ℝ × ℝ) (hi : I ∈ (A n).tiles) :
      I.2-I.1 ≤ B*d n ∧ d n ≤ (2*K)*(I.2-I.1) := by
    have hw := (A n).within I hi
    have hb := ((A n).positive I hi).le
    have h₁ : I.1 ∈ Icc 0 P := ⟨hw.1,hb.trans hw.2⟩
    have h₂ : I.2 ∈ Icc 0 P := ⟨hw.1.trans hb,hw.2⟩
    exact radial_chord_lengths (r := fun t => r t+g n t) hω hb (hshort n I hi)
      ((positive _ h₁).trans (le_add_of_nonneg_right (gpos n _ h₁)))
      ((positive _ h₂).trans (le_add_of_nonneg_right (gpos n _ h₂)))
      (he' n) (lip n I hi) (hch n I hi)
  have Gmem {n I} (hi : I ∈ (G n).tiles) : I ∈ (A n).tiles ∧ good n I := Packing.mem_select.mp hi
  have hgood : Tendsto (fun n => (G n).mass) atTop (𝓝 0) := by
    apply packing_of_approximate_chords (K := 2*K) pieces hω {0,L,-L} G g v
      (fun n => B*d n) (fun n => L*W n) (fun n => L*ε n*(2*K)) e
      (by simpa using hd'.const_mul B) (by simpa using hW.const_mul L)
      (by simpa using (hε'.const_mul L).mul_const (2*K)) he
      (fun n => mul_nonneg (mul_nonneg hL (hε n).le) (by positivity)) he₀ hn
      (fun n I hi => (lengths n I (Gmem hi).1).1) (fun n I hi => (lengths n I (Gmem hi).1).2)
      hamp _ (fun n I hi => hch n I (Gmem hi).1)
    intro n I hi
    obtain ⟨hI,free⟩ := Gmem hi
    have hw := (A n).within I hI
    have hb := ((A n).positive I hI).le
    have hδ := mul_nonneg (mul_nonneg (mul_nonneg hL (hε n).le) (by positivity : 0 ≤ 2*K))
      (sub_nonneg.mpr hb)
    have hg : g n I.2-g n I.1 = L*((Z n).wave I.2-(Z n).wave I.1) := by dsimp [g]; ring
    rcases (Z n).slope_cases ⟨hw.1,hb.trans hw.2⟩ ⟨hw.1.trans hb,hw.2⟩ hb free with lo|up|down
    · refine ⟨0,by simp,?_⟩
      rw [zero_mul,sub_zero,hg,abs_mul,abs_of_nonneg hL]
      have h₁ := mul_le_mul_of_nonneg_left lo hL
      have h₂ := mul_le_mul_of_nonneg_left (lengths n I hI).2 (mul_nonneg hL (hε n).le)
      dsimp [s] at h₁
      nlinarith only [h₁,h₂]
    · refine ⟨L,by simp,?_⟩
      simpa [hg,up] using hδ
    · refine ⟨-L,by simp,?_⟩
      rw [hg,down,neg_mul,mul_neg,sub_self,abs_zero]
      exact hδ
  have count (n) : d n*((Z n).large (s n)).card ≤ ε n := by
    apply le_of_mul_le_mul_left _ (hε n)
    have h := weak n (s n) (hs n)
    have hsq : (ε n)^2 = W n := Real.sq_sqrt (hW₀ n).le
    dsimp [s] at h
    nlinarith only [h,hsq]
  have hbad (n) : (H n).mass ≤ (6*B)*ε n := by
    have hm := (H n).mass_hit_bound ((Z n).marks (s n)) (mul_nonneg hB (hd n).le)
      (fun I hi => (lengths n I (Packing.mem_select.mp hi).1).1) (fun I hi => by
        have hI := (Packing.mem_select.mp hi).2
        simpa [good] using hI)
    have cm : (((Z n).marks (s n)).card : ℝ) ≤ 3*((Z n).large (s n)).card := by
      exact_mod_cast (Z n).card_marks (s n)
    have t₁ := mul_le_mul_of_nonneg_left cm (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (mul_nonneg hB (hd n).le))
    have t₂ := mul_le_mul_of_nonneg_left (count n) (mul_nonneg (by norm_num : (0:ℝ) ≤ 6) hB)
    nlinarith only [hm,t₁,t₂]
  have hH : Tendsto (fun n => (H n).mass) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hε'.const_mul (6*B)) (fun n => (H n).mass_nonneg) hbad
  simpa only [G,H,Packing.mass_select_add,add_zero] using hgood.add hH

end Marsh.EqualChordMass

import KanazawaSalvati.FiniteRank.Layer
import KanazawaSalvati.FiniteRank.Polygonal

/-! Rank induction for a background curve and a direction field. The slope
budget is fixed before choosing the direction field, its breakpoints, the
time, or the allowed height. This is needed for the polygonal construction. -/
namespace WellNestedWordProblem.MCFG.FiniteRank

open Set WellNestedWordProblem.MCFG.RankThree

private theorem no_one_chain {B : PlanePath}
    (simple : ∀ ⦃a b : ℝ⦄, 0 ≤ a → a < b → b ≤ 7 → b-a < 7 → B a ≠ B b)
    {T : ℝ} (hT : 0 < T) (hT' : T ≤ 1) : ¬ HasChain 1 B T := by
  rintro ⟨S,h⟩
  let t : Icc (0:ℝ) T := ⟨T,hT.le,le_rfl⟩
  let p := (S t).spans 0
  have hlen : p.2-p.1 = 7-T := by simpa [p,t,mass,Fin.sum_univ_one,Span.length] using h.mass_eq t
  have he : B p.2-B p.1 = 0 := by simpa [p,displacement,Fin.sum_univ_one] using h.balance t
  exact simple ((S t).lower 0) (by linarith) ((S t).upper 0) (by linarith) (sub_eq_zero.mp he).symm

/-- A single tooth has a Lipschitz budget equal to its slope. -/
private theorem tooth_band {L H : ℝ} {Z : Finset ℝ}
    (hL : 0 < L) (h0 : 0 ∈ Z) (h7 : 7 ∈ Z)
    (hheight : ∀ x ∈ Icc (0:ℝ) 7, tooth Z x ≤ H/L) :
    Band L H (fun x => L*tooth Z x) := by
  refine ⟨fun x y => ?_, by simp [tooth_zero h0], by simp [tooth_zero h7],
    fun _ _ => mul_nonneg hL.le Metric.infDist_nonneg, fun x hx => ?_⟩
  · rw [← mul_sub,abs_mul,abs_of_nonneg hL.le]
    exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using (tooth_lip Z).dist_le_mul x y) hL.le
  · simpa only [mul_comm L] using (le_div_iff₀ hL).mp (hheight x hx)

/-- Offset the base in a fixed direction at each parameter value. -/
noncomputable def offset (B V : PlanePath) (F : ℝ → ℝ) (x : ℝ) : Plane := B x + F x • V x

/-- The single mathematical input to the common construction of tooth layers:
a sufficiently steep perturbation can increase the obstructed rank by one. -/
def WaveRankStep (bad : ℕ → PlanePath → ℝ → Prop) : Prop :=
  ∀ {r : ℕ} {T L bnd : ℝ} {B : PlanePath} {anchors : Finset ℝ} {R : Finset ℝ → PlanePath},
    WaveFamily L anchors R → 0 < T → 0 < L → 0 ≤ bnd →
    2*8^(Fintype.card (End (r+1)))*bnd < L → Continuous B →
    (∀ x ∈ Icc (0:ℝ) 7, ∀ y ∈ Icc (0:ℝ) 7, ‖B x-B y‖ ≤ bnd*|x-y|) →
    bad r B T → ∀ ε > (0:ℝ), ∃ Z : Finset ℝ, anchors ⊆ Z ∧ 0 ∈ Z ∧ 7 ∈ Z ∧
      (∀ x ∈ Icc 0 7, tooth Z x ≤ ε) ∧ bad (r+1) (fun x => B x+R Z x) T

/-- The arithmetic data that each newly chosen spatial mesh must retain. -/
def WaveRankStepWith (good : Finset ℝ → Finset ℝ → Prop) (bad : ℕ → PlanePath → ℝ → Prop) : Prop :=
  ∀ {r : ℕ} {T L bnd : ℝ} {B : PlanePath} {anchors : Finset ℝ} {R : Finset ℝ → PlanePath},
    WaveFamily L anchors R → 0 < T → 0 < L → 0 ≤ bnd →
    2*8^(Fintype.card (End (r+1)))*bnd < L → Continuous B →
    (∀ x ∈ Icc (0:ℝ) 7, ∀ y ∈ Icc (0:ℝ) 7, ‖B x-B y‖ ≤ bnd*|x-y|) →
    bad r B T → ∀ ε > (0:ℝ), ∃ Z : Finset ℝ, good anchors Z ∧ anchors ⊆ Z ∧ 0 ∈ Z ∧ 7 ∈ Z ∧
      (∀ x ∈ Icc 0 7, tooth Z x ≤ ε) ∧ bad (r+1) (fun x => B x+R Z x) T

/-- Slope and height budgets for the common induction; `trace` records precisely
the layer data required by the caller. The parameters of the direction field
and the duration can be fixed after the slope budget. -/
def WaveConstruction (trace : Finset ℝ → ℕ → (ℝ → ℝ) → Prop)
    (bad : ℕ → PlanePath → ℝ → Prop) (B : PlanePath) (b : ℝ) (r : ℕ) : Prop :=
    ∃ Q ≥ (0:ℝ), ∀ (anchors : Finset ℝ) (V : PlanePath),
      (∀ L > 0, WaveFamily L anchors (cellWave V L)) →
      (∀ L > 0, ∀ Z : Finset ℝ, anchors ⊆ Z → Continuous (cellWave V L Z)) →
      ∀ T > (0:ℝ), T ≤ 1 → ∀ A > (0:ℝ), ∃ F : ℝ → ℝ,
        trace anchors (r-1) F ∧ Band Q A F ∧ (∀ c ∈ anchors, F c = 0) ∧ Continuous (offset B V F) ∧
        (∀ x ∈ Icc (0:ℝ) 7, ∀ y ∈ Icc (0:ℝ) 7,
          ‖offset B V F x-offset B V F y‖ ≤ (b+3*Q)*|x-y|) ∧
        bad r (offset B V F) T

/-- The same induction works with a smooth direction or one which switches
at finitely many prescribed zeros. Each step adds its slope to the scalar
budget and at most three times that slope to the Lipschitz bound of the curve. -/
theorem obstruction_by_layers_with_mesh
    (good : Finset ℝ → Finset ℝ → Prop) (trace : Finset ℝ → ℕ → (ℝ → ℝ) → Prop)
    (bad : ℕ → PlanePath → ℝ → Prop) (raise : WaveRankStepWith good bad)
    (empty : ∀ C, trace C 0 (fun _ => 0))
    (next : ∀ {C k F}, trace C k F → ∀ {m : ℕ}, 0 < m → ∀ {Z : Finset ℝ},
      good C Z → C ⊆ Z → 0 ∈ Z → 7 ∈ Z → trace C (k+1) (fun x => F x+(m:ℝ)*tooth Z x))
     {B : PlanePath} {b : ℝ} (hb : 0 ≤ b) (cont : Continuous B)
    (lip : ∀ x ∈ Icc (0:ℝ) 7, ∀ y ∈ Icc (0:ℝ) 7, ‖B x-B y‖ ≤ b*|x-y|)
    (base : ∀ {T : ℝ}, 0 < T → T ≤ 1 → bad 1 B T)
    (r : ℕ) (hr : 0 < r) :
    WaveConstruction trace bad B b r := by
  induction r, hr using Nat.le_induction with
  | base =>
    refine ⟨0, le_rfl, fun C V _ _ T hT hT' A hA => ⟨fun _ => 0,empty C, ?_, by simp, ?_⟩⟩
    · exact ⟨by simp, rfl, rfl, fun _ _ => le_rfl, fun _ _ => hA.le⟩
    · have h : offset B V (fun _ => 0) = B := by funext x; simp [offset]
      simpa only [h,mul_zero,add_zero] using And.intro cont (And.intro lip (base hT hT'))
  | succ r hr ih =>
    obtain ⟨Q,hQ,previous⟩ := ih
    let b' := b+3*Q
    have hb' : 0 ≤ b' := by dsimp [b']; positivity
    obtain ⟨m, hbig⟩ := exists_nat_gt (2*8^(Fintype.card (End (r+1)))*b')
    let L := (m:ℝ)
    have hL : 0 < L := lt_of_le_of_lt (by positivity) hbig
    have hm : 0 < m := Nat.cast_pos.mp hL
    refine ⟨Q+L, add_nonneg hQ hL.le, ?_⟩
    intro anchors V family continuous_wave T hT hT' A hA
    obtain ⟨F,layers,hF,zeroF,contF,lipF,hn⟩ :=
      previous anchors V family continuous_wave T hT hT' (A/2) (by positivity)
    have wave := family L hL
    obtain ⟨Z,hgood,hZ,h0,h7,height,hnew⟩ := raise wave hT hL hb' hbig contF lipF hn
      (min 1 ((A/2)/L)) (lt_min zero_lt_one (by positivity))
    have eq : offset B V (fun x => F x + L*tooth Z x) =
        fun x => offset B V F x + cellWave V L Z x := by
      funext x; simp only [offset,cellWave,add_smul,add_assoc]
    refine ⟨fun x => F x+L*tooth Z x, ?_, ?_, ?_, ?_, ?_, eq ▸ hnew⟩
    · have count : r-1+1 = (r+1)-1 := by omega
      exact count ▸ next layers hm hgood hZ h0 h7
    · convert hF.add (tooth_band hL h0 h7 (fun x hx => (height x hx).trans (min_le_right ..))) using 1
      ring
    · intro c hc; simp [zeroF c hc,tooth_zero (hZ hc)]
    · rw [eq]; exact contF.add (continuous_wave L hL Z hZ)
    · intro x hx y hy
      rw [eq]
      have slow := wave.slow hZ (fun t ht => (height t ht).trans (min_le_left ..)) x hx y hy
      change ‖(_ + _) - (_ + _)‖ ≤ _
      rw [add_sub_add_comm]
      calc
        _ ≤ _ := norm_add_le _ _
        _ ≤ (b+3*(Q+L))*|x-y| := by linarith only [lipF x hx y hy, slow, add_le_add (lipF x hx y hy) slow]

theorem obstruction_by_layers (bad : ℕ → PlanePath → ℝ → Prop) (raise : WaveRankStep bad) {B : PlanePath} {b : ℝ} (hb : 0 ≤ b) (cont : Continuous B)
    (lip : ∀ x ∈ Icc (0:ℝ) 7, ∀ y ∈ Icc (0:ℝ) 7, ‖B x-B y‖ ≤ b*|x-y|)
    (base : ∀ {T : ℝ}, 0 < T → T ≤ 1 → bad 1 B T)
    (r : ℕ) (hr : 0 < r) :
    ∃ Q ≥ (0:ℝ), ∀ (anchors : Finset ℝ) (V : PlanePath),
      (∀ L > 0, WaveFamily L anchors (cellWave V L)) →
      (∀ L > 0, ∀ Z : Finset ℝ, anchors ⊆ Z → Continuous (cellWave V L Z)) →
      ∀ T > (0:ℝ), T ≤ 1 → ∀ A > (0:ℝ), ∃ F : ℝ → ℝ,
        ToothLayers anchors (r-1) F ∧ Band Q A F ∧ (∀ c ∈ anchors, F c = 0) ∧ Continuous (offset B V F) ∧
        (∀ x ∈ Icc (0:ℝ) 7, ∀ y ∈ Icc (0:ℝ) 7,
          ‖offset B V F x-offset B V F y‖ ≤ (b+3*Q)*|x-y|) ∧
        bad r (offset B V F) T := by
  apply obstruction_by_layers_with_mesh (fun _ _ => True) ToothLayers bad
  · intro r T L b B C R w hT hL hb hbig hc hl hn e he
    obtain ⟨Z,hZ⟩ := raise w hT hL hb hbig hc hl hn e he
    exact ⟨Z,trivial,hZ⟩
  · exact fun _ => .zero
  · exact fun h _ hm _ _ hC h0 h7 => h.step (Nat.cast_pos.mpr hm) hC h0 h7
  · exact hb
  · exact cont
  · exact lip
  · exact base
  · exact hr

theorem obstruction_by_waves_with_layers {B : PlanePath} {b : ℝ} (hb : 0 ≤ b) (cont : Continuous B)
    (lip : ∀ x ∈ Icc (0:ℝ) 7, ∀ y ∈ Icc (0:ℝ) 7, ‖B x-B y‖ ≤ b*|x-y|)
    (simple : ∀ ⦃a b : ℝ⦄, 0 ≤ a → a < b → b ≤ 7 → b-a < 7 → B a ≠ B b)
    (r : ℕ) (hr : 0 < r) :
    ∃ Q ≥ (0:ℝ), ∀ (anchors : Finset ℝ) (V : PlanePath),
      (∀ L > 0, WaveFamily L anchors (cellWave V L)) →
      (∀ L > 0, ∀ Z : Finset ℝ, anchors ⊆ Z → Continuous (cellWave V L Z)) →
      ∀ T > (0:ℝ), T ≤ 1 → ∀ A > (0:ℝ), ∃ F : ℝ → ℝ,
        ToothLayers anchors (r-1) F ∧ Band Q A F ∧ (∀ c ∈ anchors, F c = 0) ∧ Continuous (offset B V F) ∧
        (∀ x ∈ Icc (0:ℝ) 7, ∀ y ∈ Icc (0:ℝ) 7,
          ‖offset B V F x-offset B V F y‖ ≤ (b+3*Q)*|x-y|) ∧
        ¬ HasChain r (offset B V F) T := by
  exact obstruction_by_layers (fun r γ T => ¬ HasChain r γ T) (@WaveFamily.add_layer)
    hb cont lip (no_one_chain simple) r hr

theorem obstruction_by_waves {B : PlanePath} {b : ℝ} (hb : 0 ≤ b) (cont : Continuous B)
    (lip : ∀ x ∈ Icc (0:ℝ) 7, ∀ y ∈ Icc (0:ℝ) 7, ‖B x-B y‖ ≤ b*|x-y|)
    (simple : ∀ ⦃a b : ℝ⦄, 0 ≤ a → a < b → b ≤ 7 → b-a < 7 → B a ≠ B b)
    (r : ℕ) (hr : 0 < r) :
    ∃ Q ≥ (0:ℝ), ∀ (anchors : Finset ℝ) (V : PlanePath),
      (∀ L > 0, WaveFamily L anchors (cellWave V L)) →
      (∀ L > 0, ∀ Z : Finset ℝ, anchors ⊆ Z → Continuous (cellWave V L Z)) →
      ∀ T > (0:ℝ), T ≤ 1 → ∀ A > (0:ℝ), ∃ F : ℝ → ℝ,
        Band Q A F ∧ (∀ c ∈ anchors, F c = 0) ∧ Continuous (offset B V F) ∧
        (∀ x ∈ Icc (0:ℝ) 7, ∀ y ∈ Icc (0:ℝ) 7,
          ‖offset B V F x-offset B V F y‖ ≤ (b+3*Q)*|x-y|) ∧
        ¬ HasChain r (offset B V F) T := by
  obtain ⟨Q,hQ,build⟩ := obstruction_by_waves_with_layers hb cont lip simple r hr
  refine ⟨Q,hQ,fun C V fam hw T hT hT' A hA => ?_⟩
  obtain ⟨F,_,hF⟩ := build C V fam hw T hT hT' A hA
  exact ⟨F,hF⟩

end WellNestedWordProblem.MCFG.FiniteRank

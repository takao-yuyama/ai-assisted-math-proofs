import KanazawaSalvati.FiniteRank.Observations
import KanazawaSalvati.FiniteRank.Perturbation
import KanazawaSalvati.FiniteRank.RationalWaves

/-! The finite observation induction uses the same tooth and slope budgets
as the continuous construction. Its base needs just one interior observation. -/
namespace WellNestedWordProblem.MCFG.FiniteRank
open WellNestedWordProblem.MCFG.RankThree Set

theorem simple_finite_obstruction {B : PlanePath}
    (simple : ∀ ⦃a b : ℝ⦄, 0 ≤ a → a < b → b ≤ 7 → b-a < 7 → B a ≠ B b)
    {T : ℝ} (hT : 0 < T) (hT' : T ≤ 1) : FiniteObstruction 1 B T := by
  classical
  let t : Icc (0:ℝ) T := ⟨T/2, by constructor <;> linarith⟩
  refine ⟨{t}, fun u hu => ?_, ?_⟩
  · have he : u = t := by simpa using hu
    rw [he]; change T/2<T; linarith
  · rintro ⟨S,hm,hb,_⟩
    let u : ({t} : Finset (Icc (0:ℝ) T)) := ⟨t,by simp⟩
    let p := (S u).spans 0
    have length : p.2-p.1=7-T/2 := by
      simpa [p,u,t,mass,Span.length,Fin.sum_univ_one] using sub_eq_zero.mp (abs_nonpos_iff.mp (hm u))
    have neutral : B p.2-B p.1=0 := by
      simpa [p,displacement,Fin.sum_univ_one] using norm_le_zero_iff.mp (hb u)
    exact simple ((S u).lower 0) (by linarith) ((S u).upper 0) (by linarith) (sub_eq_zero.mp neutral).symm

/-- Construction with finite infeasibility at every positive rank, conditional only
on the supplied one-layer theorem. -/
theorem obstruct_by_finite_layers (raise : WaveRankStep FiniteObstruction) {B : PlanePath} {b : ℝ} (hb : 0 ≤ b) (cont : Continuous B)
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
        FiniteObstruction r (offset B V F) T := by
  exact obstruction_by_layers FiniteObstruction raise hb cont lip (simple_finite_obstruction simple) r hr

theorem RationalToothLayers.toToothLayers {C k F} (h : RationalToothLayers C k F) :
    ToothLayers C k F := by
  induction h with
  | zero => exact .zero
  | step _ hm _ hC h0 h7 ih => exact ih.step (Nat.cast_pos.mpr hm) hC h0 h7

/-- For rational anchors, the same induction can retain integer slopes and
rational zeros of every layer. -/
theorem obstruct_by_rational_layers
    (raise : WaveRankStepWith AddsOnlyRationals FiniteObstruction) {B : PlanePath} {b : ℝ} (hb : 0 ≤ b) (cont : Continuous B)
    (lip : ∀ x ∈ Icc (0:ℝ) 7, ∀ y ∈ Icc (0:ℝ) 7, ‖B x-B y‖ ≤ b*|x-y|)
    (simple : ∀ ⦃a b : ℝ⦄, 0 ≤ a → a < b → b ≤ 7 → b-a < 7 → B a ≠ B b)
    (r : ℕ) (hr : 0 < r) :
    ∃ Q ≥ (0:ℝ), ∀ (anchors : Finset ℝ) (V : PlanePath), (anchors : Set ℝ) ⊆ rationalParameters →
      (∀ L > 0, WaveFamily L anchors (cellWave V L)) →
      (∀ L > 0, ∀ Z : Finset ℝ, anchors ⊆ Z → Continuous (cellWave V L Z)) →
      ∀ T > (0:ℝ), T ≤ 1 → ∀ A > (0:ℝ), ∃ F : ℝ → ℝ,
        RationalToothLayers anchors (r-1) F ∧ Band Q A F ∧ (∀ c ∈ anchors, F c = 0) ∧ Continuous (offset B V F) ∧
        (∀ x ∈ Icc (0:ℝ) 7, ∀ y ∈ Icc (0:ℝ) 7,
          ‖offset B V F x-offset B V F y‖ ≤ (b+3*Q)*|x-y|) ∧
        FiniteObstruction r (offset B V F) T := by
  let trace (C : Finset ℝ) (k : ℕ) (F : ℝ → ℝ) :=
    (C : Set ℝ) ⊆ rationalParameters → RationalToothLayers C k F
  have next {C k F} (h : trace C k F) {m : ℕ} (hm : 0 < m) {Z : Finset ℝ}
      (hz : AddsOnlyRationals C Z) (keep : C ⊆ Z) (h0 : 0 ∈ Z) (h7 : 7 ∈ Z) :
      trace C (k+1) (fun x => F x+(m:ℝ)*tooth Z x) := fun hC =>
    (h hC).step hm (fun {_} h => (hz _ h).elim (fun h => hC h) id) keep h0 h7
  obtain ⟨Q,hQ,build⟩ := obstruction_by_layers_with_mesh AddsOnlyRationals trace FiniteObstruction
    raise (fun _ _ => .zero) (@next) hb cont lip (simple_finite_obstruction simple) r hr
  refine ⟨Q,hQ,fun C V hC family wave T hT hT' A hA => ?_⟩
  obtain ⟨F,proof,rest⟩ := build C V family wave T hT hT' A hA
  exact ⟨F,proof hC,rest⟩

end WellNestedWordProblem.MCFG.FiniteRank

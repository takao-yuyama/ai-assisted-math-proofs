import Marsh.ReturnRadial

/-! A periodic trace taking exactly the lattice value on each grid vertex.
Away from those vertices it agrees with the continuum curve; continuity of
the traces is unnecessary for compactness when the uniform error tends to 0. -/
namespace Marsh.GridTrace
open Marsh.ReturnRadial Set Filter
open scoped Topology

def IsVertex (g : GridWord) (t : ℝ) (i : ℕ) : Prop :=
  i ≤ g.size ∧ (t = g.time i ∨ t = g.time i+1)

theorem time_zero (g : GridWord) : g.time 0 = 0 := by simp [GridWord.time]
theorem time_size (g : GridWord) : g.time g.size = 1 := div_self g.size_pos.ne'

theorem same_point (g : GridWord) (closed : g.point g.size = g.point 0) {t : ℝ} {i j : ℕ}
    (hi : IsVertex g t i) (hj : IsVertex g t j) : g.point i = g.point j := by
  have hi0 := (g.time_mem hi.1).1
  have hi1 := (g.time_mem hi.1).2
  have hj0 := (g.time_mem hj.1).1
  have hj1 := (g.time_mem hj.1).2
  rcases hi.2 with hi | hi <;> rcases hj.2 with hj | hj
  · exact congrArg g.point (g.time_strict.injective (hi.symm.trans hj))
  · have ieq : i = g.size := g.time_strict.injective (by rw [time_size]; linarith)
    have jeq : j = 0 := g.time_strict.injective (by rw [time_zero]; linarith)
    simpa only [ieq,jeq] using closed
  · have ieq : i = 0 := g.time_strict.injective (by rw [time_zero]; linarith)
    have jeq : j = g.size := g.time_strict.injective (by rw [time_size]; linarith)
    simpa only [ieq,jeq] using closed.symm
  · exact congrArg g.point (g.time_strict.injective (by linarith))

noncomputable def trace (g : GridWord) (B : ℝ → Plane) (α t : ℝ) : Plane := by
  classical
  exact if h : ∃ i, IsVertex g t i then B 0 + (α*g.size)⁻¹ • g.point h.choose else B t

theorem trace_vertex (g : GridWord) (B : ℝ → Plane) (α : ℝ) (closed : g.point g.size = g.point 0)
    {t : ℝ} {i : ℕ} (hv : IsVertex g t i) :
    trace g B α t = B 0+(α*g.size)⁻¹ • g.point i := by
  classical
  have h : ∃ k, IsVertex g t k := ⟨_,hv⟩
  simp only [trace,dite_eq_left h,same_point g closed h.choose_spec hv]

theorem trace_close (g : GridWord) {B : ℝ → Plane} (period : Function.Periodic B 1)
    {α C : ℝ} (hα : 0 < α) (hC : 0 ≤ C) (fit : g.Fits B α C) (t : ℝ) :
    ‖trace g B α t-B t‖ ≤ C/(α*g.size) := by
  classical
  have scale := mul_pos hα g.size_pos
  by_cases h : ∃ i, IsVertex g t i
  · let i := h.choose
    have hv : IsVertex g t i := h.choose_spec
    have bp : B t = B (g.time i) := by
      rcases hv.2 with ht | ht
      · exact congrArg B ht
      · rw [ht]; exact period _
    have eq : (α*g.size) • (trace g B α t-B t) = g.point i-(α*g.size) • (B (g.time i)-B 0) := by
      simp only [trace,dite_eq_left h,bp,smul_sub,smul_add,smul_smul,mul_inv_cancel₀ scale.ne',one_smul]
      change _ = g.point h.choose - _
      abel
    apply (le_div_iff₀ scale).mpr
    rw [mul_comm, ← Real.norm_of_nonneg scale.le, ← norm_smul,eq]
    exact fit i hv.1
  · simp [trace,h,div_nonneg hC scale.le]

theorem trace_chord {g : GridWord} (B : ℝ → Plane) {α : ℝ} (closed : g.point g.size = g.point 0)
    {s t : ℝ} {i j : ℕ} (hi : IsVertex g s i) (hj : IsVertex g t j) :
    trace g B α t-trace g B α s = (α*g.size)⁻¹ • (g.point j-g.point i) := by
  rw [trace_vertex g B α closed hi,trace_vertex g B α closed hj,smul_sub]; abel

theorem forward_cost (g : GridWord) {α : ℝ} (hα : 0 < α) {i j : ℕ} (ij : i ≤ j) (jN : j ≤ g.size) :
    ‖(α*g.size)⁻¹ • (g.point j-g.point i)‖ ≤ α⁻¹*(g.time j-g.time i) := by
  have scale := mul_pos hα g.size_pos
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr scale.le)]
  refine (mul_le_mul_of_nonneg_left (g.segment_bound ij jN) (inv_nonneg.mpr scale.le)).trans_eq ?_
  dsimp [GridWord.time]; field_simp

theorem wrap_cost (g : GridWord) {α : ℝ} (hα : 0 < α) (closed : g.point g.size = g.point 0)
    {i j : ℕ} (ij : i ≤ j) (jN : j ≤ g.size) :
    ‖(α*g.size)⁻¹ • (g.point i-g.point j)‖ ≤ α⁻¹*((g.time i+1)-g.time j) := by
  have a := forward_cost g hα (Nat.zero_le i) (ij.trans jN)
  have b := forward_cost g hα jN le_rfl
  rw [time_zero] at a; rw [time_size] at b
  have split : (α*g.size)⁻¹ • (g.point i-g.point j) =
      (α*g.size)⁻¹ • (g.point i-g.point 0)+(α*g.size)⁻¹ • (g.point g.size-g.point j) := by
    rw [closed,← smul_add]; congr 1; abel
  rw [split]
  exact (norm_add_le ..).trans ((add_le_add a b).trans_eq (by ring))

theorem trace_chord_converges (g : ℕ → GridWord) {B : ℝ → Plane}
    (period : Function.Periodic B 1) (cont : Continuous B) {α C : ℝ}
    (hα : 0 < α) (hC : 0 ≤ C) (fits : ∀ n, (g n).Fits B α C)
    (grow : Tendsto (fun n => ((g n).size : ℝ)) atTop atTop)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) {p : ℕ → ℝ × ℝ} {I : ℝ × ℝ}
    (hp : Tendsto p atTop (𝓝 I)) :
    Tendsto (fun n => trace (g (k n)) B α (p n).2-trace (g (k n)) B α (p n).1)
      atTop (𝓝 (B I.2-B I.1)) := by
  have small : Tendsto (fun n => C/(α*(g (k n)).size)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((grow.comp hk).const_mul_atTop hα)
  have clos {x : ℕ → ℝ} {v : ℝ} (hx : Tendsto x atTop (𝓝 v)) :
      Tendsto (fun n => trace (g (k n)) B α (x n)) atTop (𝓝 (B v)) := by
    apply Filter.Tendsto.congr' (f₁:=fun n => (trace (g (k n)) B α (x n)-B (x n))+B (x n)) (by simp)
    simpa using (squeeze_zero_norm (fun n => trace_close _ period hα hC (fits _) (x n)) small).add
      (cont.continuousAt.tendsto.comp hx)
  exact (clos (continuous_snd.tendsto I |>.comp hp)).sub (clos (continuous_fst.tendsto I |>.comp hp))

#print axioms trace_close
#print axioms trace_chord_converges
end Marsh.GridTrace

import KanazawaSalvati.FiniteRank.Window

/-! Piecewise affine endpoint clocks between finitely many balanced observations.
The input is a window on which the ordered components have been matched. -/

namespace WellNestedWordProblem.MCFG.FiniteRank
open WellNestedWordProblem.MCFG.RankThree Set BigOperators

private def blend (u x y : ℝ) := (1-u)*x+u*y

private theorem blend_order {x y v w u : ℝ} (hu : u ∈ Icc (0:ℝ) 1)
    (hx : x ≤ v) (hy : y ≤ w) : blend u x y ≤ blend u v w :=
  add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hu.2)) (mul_le_mul_of_nonneg_left hy hu.1)

private theorem blend_strict {x y v w u : ℝ} (hu : u ∈ Icc (0:ℝ) 1)
    (hx : x < v) (hy : y < w) : blend u x y < blend u v w := by
  by_cases h : u = 0
  · simp [h,blend,hx]
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hx.le (sub_nonneg.mpr hu.2))
      (mul_lt_mul_of_pos_left hy (lt_of_le_of_ne hu.1 (Ne.symm h)))

private theorem blend_time {u v x y : ℝ} (ht : u ≤ v) (h : x ≤ y) :
    blend u x y ≤ blend v x y := by
  unfold blend; nlinarith only [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr h)]

private theorem blend_time_rev {u v x y : ℝ} (ht : u ≤ v) (h : y ≤ x) :
    blend v x y ≤ blend u x y := by
  unfold blend; nlinarith only [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr h)]

private def blendSpans {r : ℕ} (u : ℝ) (p q : Layout 7 r) (i : Fin r) : Span :=
  (blend u (p.spans i).1 (q.spans i).1,blend u (p.spans i).2 (q.spans i).2)

private theorem mass_blend {r} (u : ℝ) (p q : Layout 7 r) :
    mass (blendSpans u p q) = blend u (mass p.spans) (mass q.spans) := by
  unfold mass Span.length blendSpans blend
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by dsimp; ring)

/-- For matched nested components, the sum of the absolute endpoint travel is
exactly the lost mass. -/
theorem sum_endpoint_travel {r} {p q : Fin r → Span}
    (h : ∀ i, (p i).1 ≤ (q i).1 ∧ (q i).2 ≤ (p i).2) :
    ∑ i : End r, |coord q i-coord p i| = mass p-mass q := by
  rw [show (∑ i : End r, |coord q i-coord p i|) = ∑ i : End r, (advance q i-advance p i) by
    apply Finset.sum_congr rfl
    rintro ⟨i,b⟩ _
    cases b
    · exact abs_of_nonneg (sub_nonneg.mpr (h i).1)
    · change |(q i).2-(p i).2| = -(q i).2 - -(p i).2
      rw [abs_of_nonpos (sub_nonpos.mpr (h i).2)]; ring,
    Finset.sum_sub_distrib,sum_advance,sum_advance]
  ring

/-- On every subwindow the total endpoint travel equals the elapsed time. -/
theorem total_travel_on_window {r a b} {γ : PlanePath} (W : StableEnds γ r a b)
    {s t : Icc a b} (hst : s ≤ t) :
    ∑ i : End r, |coord (W.spans t) i-coord (W.spans s) i| = t.val-s.val := by
  rw [sum_endpoint_travel (fun i => ⟨W.ends_mono i hst,W.ends_anti i hst⟩),W.mass_eq,W.mass_eq]
  ring

private theorem disp_motion {r : ℕ} {γ : PlanePath} {M : ℝ}
    (lip : ∀ x ∈ Icc (0:ℝ) 7, ∀ y ∈ Icc 0 7, ‖γ x-γ y‖ ≤ M*|x-y|)
    {p q : Fin r → Span} (hp : ∀ i : End r, coord p i ∈ Icc (0:ℝ) 7)
    (hq : ∀ i : End r, coord q i ∈ Icc (0:ℝ) 7)
    (h : ∀ i, (p i).1 ≤ (q i).1 ∧ (q i).2 ≤ (p i).2) :
    ‖displacement γ q-displacement γ p‖ ≤ M*(mass p-mass q) := by
  rw [← sum_signed,← sum_signed,← Finset.sum_sub_distrib,← sum_endpoint_travel h,Finset.mul_sum]
  apply (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  rintro ⟨i,b⟩ _
  cases b
  · change ‖-γ (coord q (i,false))-(-γ (coord p (i,false)))‖ ≤ _
    rw [show -γ (coord q (i,false))-(-γ (coord p (i,false))) =
      -(γ (coord q (i,false))-γ (coord p (i,false))) by abel, norm_neg]
    exact lip _ (hq (i,false)) _ (hp (i,false))
  · exact lip _ (hq (i,true)) _ (hp (i,true))

/-- One sufficiently separated starting snapshot forces a componentwise match
at every pair of later snapshots in a short window. -/
theorem match_window_observations {r n : ℕ} {time : ℕ → ℝ} (ht : Monotone time)
    {P : ℕ → Layout 7 r} (massAt : ∀ j ≤ n, mass (P j).spans = 7-time j)
    (start : Wide (P 0) (3*(time n-time 0)))
    (inside : ∀ j k, j ≤ k → k ≤ n → cover (P k).spans ⊆ cover (P j).spans) :
    (∀ j ≤ n, Wide (P j) 0) ∧ (∀ j k, j ≤ k → k ≤ n → ∀ i,
      ((P j).spans i).1 ≤ ((P k).spans i).1 ∧ ((P k).spans i).2 ≤ ((P j).spans i).2) := by
  let D := time n-time 0
  have hD : 0 ≤ D := sub_nonneg.mpr (ht (Nat.zero_le _))
  have single (j : ℕ) (hj : j ≤ n) (i : Fin r) := match_layout (P 0) (P j)
    (wide_mono start (by linarith)) (inside 0 j (Nat.zero_le _) hj) (fun v => by
      rw [massAt 0 (Nat.zero_le _),massAt j hj]
      linarith [start.1 v,ht hj]) i
  have long (j : ℕ) (hj : j ≤ n) (i : Fin r) : D < ((P j).spans i).length := by
    have h (v : Fin r) : 0 ≤ ((P 0).spans v).length-((P j).spans v).length := by
      obtain ⟨_,hl,hr⟩ := single j hj v
      unfold Span.length; linarith
    have lost := Finset.single_le_sum (s := Finset.univ) (fun v _ => h v) (Finset.mem_univ i)
    rw [Finset.sum_sub_distrib,← mass,← mass,massAt 0 (Nat.zero_le _),massAt j hj] at lost
    dsimp [D]; linarith [start.1 i,ht hj]
  have wide (j : ℕ) (hj : j ≤ n) : Wide (P j) 0 := by
    refine ⟨fun i => hD.trans_lt (long j hj i),fun i k hik => ?_⟩
    linarith [(single j hj i).2.2,(single j hj k).2.1,start.2 i k hik]
  refine ⟨wide,fun j k hjk hk i => (match_layout _ _ (wide j (hjk.trans hk)) (inside j k hjk hk) ?_ i).2⟩
  intro v
  rw [massAt _ (hjk.trans hk),massAt _ hk]
  have bound := long j (hjk.trans hk) v
  dsimp [D] at bound
  linarith [ht (Nat.zero_le j),ht hk]

/-- Inside a matched window, interpolate the endpoints linearly between the
observed times. StableEnds for the zero path records the *geometry*: mass and
nested endpoint clocks. Balance for γ holds with the stated interpolation error. -/
theorem interpolate_window {r n : ℕ} (hn : 0 < n) (time : ℕ → ℝ) (ht : StrictMono time)
    (P : ℕ → Layout 7 r) {γ : PlanePath} {M Δ : ℝ} (hM : 0 ≤ M)
    (lip : ∀ x ∈ Icc (0:ℝ) 7, ∀ y ∈ Icc 0 7, ‖γ x-γ y‖ ≤ M*|x-y|)
    (mesh : ∀ j < n, time (j+1)-time j ≤ Δ)
    (massAt : ∀ j ≤ n, mass (P j).spans = 7-time j)
    (balance : ∀ j ≤ n, displacement γ (P j).spans = 0)
    (start : Wide (P 0) (3*(time n-time 0)))
    (inside : ∀ j k, j ≤ k → k ≤ n → cover (P k).spans ⊆ cover (P j).spans) :
    ∃ W : StableEnds (fun _ => 0) r (time 0) (time n),
      (∀ j (hj : j ≤ n), W.spans ⟨time j,ht.monotone (Nat.zero_le _),ht.monotone hj⟩ = (P j).spans) ∧
      ∀ t, ‖displacement γ (W.spans t)‖ ≤ M*Δ := by
  classical
  obtain ⟨width,nested⟩ := match_window_observations ht.monotone massAt start inside
  let window := Icc (time 0) (time n)
  have cell (t : window) : ∃ j < n, time j ≤ t.val ∧ t.val ≤ time (j+1) := by
    have search : ∃ j, t.val ≤ time (j+1) := ⟨n-1,by rw [Nat.sub_add_cancel hn]; exact t.prop.2⟩
    let j := Nat.find search
    have hj : j ≤ n-1 := Nat.find_min' search (by rw [Nat.sub_add_cancel hn]; exact t.prop.2)
    refine ⟨j,by omega,?_,Nat.find_spec search⟩
    cases e : j with
    | zero => exact t.prop.1
    | succ k =>
      have hk : k < Nat.find search := by change k < j; omega
      exact le_of_lt (lt_of_not_ge (Nat.find_min search hk))
  choose j hj lower upper using cell
  let frac (t : window) := (t.val-time (j t))/(time (j t+1)-time (j t))
  have pos (i : ℕ) : 0 < time (i+1)-time i := sub_pos.mpr (ht (Nat.lt_succ_self _))
  have unit (t) : frac t ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr (lower t)) (pos _).le,
    (div_le_one (pos _)).mpr (sub_le_sub_right (upper t) _)⟩
  let S (t : window) := blendSpans (frac t) (P (j t)) (P (j t+1))
  have near (t : window) (i : Fin r) :
      ((P (j t)).spans i).1 ≤ (S t i).1 ∧ (S t i).1 ≤ ((P (j t+1)).spans i).1 ∧
      ((P (j t+1)).spans i).2 ≤ (S t i).2 ∧ (S t i).2 ≤ ((P (j t)).spans i).2 := by
    obtain ⟨hl,hr⟩ := nested _ _ (Nat.le_succ _) (hj t) i
    refine ⟨?_,?_,?_,?_⟩
    · simpa [S,blendSpans,blend] using blend_time (unit t).1 hl
    · simpa [S,blendSpans,blend] using blend_time (unit t).2 hl
    · simpa [S,blendSpans,blend] using blend_time_rev (unit t).2 hr
    · simpa [S,blendSpans,blend] using blend_time_rev (unit t).1 hr
  have hm (t : window) : mass (S t) = 7-t.val := by
    rw [show mass (S t) = _ from mass_blend _ _ _,massAt _ (hj t).le,massAt _ (hj t)]
    unfold blend frac
    field_simp [(pos (j t)).ne']; ring
  have sub {s t : window} (hst : s ≤ t) (i : Fin r) :
      (S s i).1 ≤ (S t i).1 ∧ (S t i).2 ≤ (S s i).2 := by
    rcases eq_or_lt_of_le hst with rfl | hst
    · exact ⟨le_rfl,le_rfl⟩
    change s.val < t.val at hst
    have order : j s ≤ j t := by
      by_contra! bad
      exact (not_lt_of_ge (lower s)) (hst.trans_le ((upper t).trans (ht.monotone bad)))
    rcases order.eq_or_lt with eq | lt
    · have f : frac s ≤ frac t := by
        dsimp [frac]; rw [eq]
        exact div_le_div_of_nonneg_right (sub_le_sub_right hst.le _) (pos _).le
      obtain ⟨hl,hr⟩ := nested _ _ (Nat.le_succ _) (hj t) i
      dsimp [S,blendSpans]; rw [eq]
      exact ⟨blend_time f hl,blend_time_rev f hr⟩
    · have mid := nested _ _ lt (hj t).le i
      exact ⟨(near s i).2.1.trans (mid.1.trans (near t i).1),
        (near t i).2.2.2.trans (mid.2.trans (near s i).2.2.1)⟩
  have valid (t : window) i : (S t i).1 < (S t i).2 := by
    apply blend_strict (unit t)
    · exact sub_pos.mp ((width _ (hj t).le).1 i)
    · exact sub_pos.mp ((width _ (hj t)).1 i)
  have sep (t : window) i k (hik : i < k) : (S t i).2 < (S t k).1 := by
    apply blend_strict (unit t)
    · simpa using (width _ (hj t).le).2 i k hik
    · simpa using (width _ (hj t)).2 i k hik
  have bounds (t : window) (i : Fin r) : 0 ≤ (S t i).1 ∧ (S t i).2 ≤ 7 :=
    ⟨((P _).lower i).trans (near t i).1,(near t i).2.2.2.trans ((P _).upper i)⟩
  let W : StableEnds (fun _ => 0) r (time 0) (time n) :=
    ⟨S,valid,sep,bounds,hm,fun t => by simp [displacement],fun i _ _ h => (sub h i).1,
      fun i _ _ h => (sub h i).2⟩
  refine ⟨W,?_,?_⟩
  · intro k hk
    let t : window := ⟨time k,ht.monotone (Nat.zero_le _),ht.monotone hk⟩
    have h₁ : j t ≤ k := ht.le_iff_le.mp (lower t)
    have h₂ : k ≤ j t+1 := ht.le_iff_le.mp (upper t)
    change S t = _
    rcases h₁.eq_or_lt with eq | lt
    · have f : frac t = 0 := by simp [frac,t,eq]
      funext i; simp [S,blendSpans,blend,f,eq]
    · have eq : j t+1 = k := by omega
      have f : frac t = 1 := by
        apply (div_eq_one_iff_eq (pos (j t)).ne').mpr
        change time k-time (j t) = time (j t+1)-time (j t)
        rw [eq]
      funext i; simp [S,blendSpans,blend,f,eq]
  · intro t
    have hq (i : End r) : coord (S t) i ∈ Icc (0:ℝ) 7 := by
      rcases i with ⟨i,b⟩
      cases b
      · exact ⟨(bounds t i).1,(valid t i).le.trans (bounds t i).2⟩
      · exact ⟨(bounds t i).1.trans (valid t i).le,(bounds t i).2⟩
    have err := disp_motion lip (coord_mem (P (j t))) hq (fun i => ⟨(near t i).1,(near t i).2.2.2⟩)
    rw [balance _ (hj t).le,sub_zero,massAt _ (hj t).le,hm t] at err
    apply err.trans (mul_le_mul_of_nonneg_left _ hM)
    linarith [upper t, mesh _ (hj t)]

end WellNestedWordProblem.MCFG.FiniteRank

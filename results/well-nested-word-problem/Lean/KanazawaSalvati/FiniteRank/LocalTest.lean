import KanazawaSalvati.FiniteRank.Sampling

/-! One finite test inside a short time interval excludes every approximately
balanced interpolation between nearby endpoint layouts. -/

namespace WellNestedWordProblem.MCFG.FiniteRank

open WellNestedWordProblem.MCFG.RankThree Set Filter BigOperators
open scoped Topology

/-- Charging each clock to the base budget and the travel strictly to its left
multiplies the accumulated budget by at most eight per clock. -/
private theorem prefix_bound {ι : Type*} [DecidableEq ι] (s : Finset ι) (x w : ι → ℝ)
    (H : ℝ) (hw : ∀ j, 0 ≤ w j)
    (h : ∀ i ∈ s, w i ≤ 7*(H+∑ j ∈ s.filter (fun j => x j < x i),w j)) :
    H + ∑ j ∈ s,w j ≤ 8^s.card*H := by
  classical
  by_cases hn : s.Nonempty
  · obtain ⟨i,hi,hmax⟩ := s.exists_max_image x hn
    let u := s.erase i
    have hu {j} (hj : j ∈ u) : j ∈ s := (Finset.mem_erase.mp hj).2
    have heq (j : ι) (hj : j ∈ u) :
        u.filter (fun k => x k < x j) = s.filter (fun k => x k < x j) := by
      rw [Finset.filter_erase]
      exact Finset.erase_eq_of_notMem (fun hi' =>
        (Finset.mem_filter.mp hi').2.not_ge (hmax j (hu hj)))
    have hrec := prefix_bound u x w H hw (fun j hj => heq j hj ▸ h j (hu hj))
    have hsub : s.filter (fun k => x k < x i) ⊆ u := by
      intro j hj
      obtain ⟨hj,hlt⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_erase.mpr ⟨fun he => (he ▸ hlt).false,hj⟩
    have hc := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hw j)
    have hsum : (∑ j ∈ u,w j)+w i = ∑ j ∈ s,w j := Finset.sum_erase_add _ _ hi
    have hcard : s.card = u.card+1 := (Finset.card_erase_add_one hi).symm
    rw [hcard,pow_succ]
    linarith only [hrec,h i hi,hc,hsum]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]
termination_by s.card
decreasing_by exact Finset.card_erase_lt_of_mem hi

private theorem travel_window {r : ℕ} {a b : ℝ} {γ : PlanePath} (W : StableEnds γ r a b)
    (hab : a ≤ b) (t : Icc a b) (j : End r) :
    |coord (W.spans t) j-coord (W.spans ⟨a,le_rfl,hab⟩) j| ≤ b-a := by
  let s : Icc a b := ⟨a,le_rfl,hab⟩
  have hs : s ≤ t := t.prop.1
  obtain ⟨i,b⟩ := j
  have hd := W.length_drop hs i
  have hl := W.ends_mono i hs
  have hr := W.ends_anti i hs
  unfold Span.length at hd
  cases b <;> apply abs_le.mpr <;> constructor <;>
    dsimp [coord,s] at * <;> linarith [t.prop.2]

/-- One spatial test on two separated, nested layouts. Its neighborhood precedes
the choice of the mesh, and its positive balance tolerance precedes the interpolation. -/
theorem WaveFamily.local_test_rational {q : ℕ} {L bnd : ℝ} {B : PlanePath}
    {anchors : Finset ℝ} {R : Finset ℝ → PlanePath} (wave : WaveFamily L anchors R)
    (hL : 0 < L) (hB : 0 ≤ bnd) (hbig : 2*8^(Fintype.card (End q))*bnd < L)
    (hb : ∀ x ∈ Icc (0:ℝ) 7, ∀ y ∈ Icc 0 7, ‖B x-B y‖ ≤ bnd*|x-y|)
    {s t : ℝ} (hst : s < t) (p z : Layout 7 q) (hw : Wide p (32*(t-s)))
    (hsub : cover z.spans ⊆ cover p.spans) (hmass : mass p.spans-mass z.spans = t-s) :
    ∃ J : Request, J.RationalEndpoints ∧ ∃ U ∈ 𝓝 (p,z), ∀ Z : Finset ℝ, anchors ⊆ Z →
      (∀ x ∈ Icc (0:ℝ) 7, tooth Z x ≤ 1) → Passes (tooth Z) J →
      ∃ e > (0:ℝ), ∀ p' z' : Layout 7 q, (p',z') ∈ U →
        ∀ {H : PlanePath} (W : StableEnds H q s t),
          W.spans ⟨s,le_rfl,hst.le⟩ = p'.spans → W.spans ⟨t,hst.le,le_rfl⟩ = z'.spans →
          ¬ (∀ u, ‖displacement (fun x => B x+R Z x) (W.spans u)‖ ≤ e) := by
  classical
  let D := t-s
  have hD : 0 < D := sub_pos.mpr hst
  let x (i : End q) := coord p.spans i
  let y (i : End q) := coord z.spans i
  let Δ (i : End q) := advance z.spans i-advance p.spans i
  let left (i : End q) := Finset.univ.filter (fun j => x j < x i)
  have hmatch := match_layout p z (wide_mono hw (by positivity)) hsub (fun i => by linarith [hw.1 i])
  have hmove (i) : |y i-x i| = Δ i ∧ Δ i ≤ D := by
    obtain ⟨he,hle⟩ := travel (fun i => (hmatch i).2) i
    exact ⟨he,hle.trans_eq hmass⟩
  have hΔ (i) : 0 ≤ Δ i := (hmove i).1 ▸ abs_nonneg _
  have hsum : ∑ i,Δ i = D := by
    simp only [Δ, Finset.sum_sub_distrib,sum_advance,D]; linarith only [hmass]
  -- If every clock could be paid for by the clocks to its left, the sum
  -- of all their travel would contradict the chosen slope.
  obtain ⟨i,hdominant⟩ : ∃ i, 7*(bnd*D + 3*L*∑ j ∈ left i,Δ j) < 3*L*Δ i := by
    by_contra! hall
    have ht := prefix_bound Finset.univ x (fun i => (3*L)*Δ i) (bnd*D)
      (fun i => mul_nonneg (by positivity) (hΔ i)) (fun i _ => by
        rw [← Finset.mul_sum]; exact hall i)
    rw [← Finset.mul_sum,hsum,Finset.card_univ] at ht
    nlinarith only [ht,mul_lt_mul_of_pos_right hbig hD,
      mul_nonneg hB hD.le,mul_nonneg hL.le hD.le]
  let Pair := Layout 7 q × Layout 7 q
  have start_coord (i : End q) := ((continuous_coord i).comp (continuous_fst (X := Layout 7 q) (Y := Layout 7 q))).tendsto (p,z)
  have end_coord (i : End q) := ((continuous_coord i).comp (continuous_snd (X := Layout 7 q) (Y := Layout 7 q))).tendsto (p,z)
  have hnear : ∀ᶠ P : Pair in 𝓝 (p,z), ∀ j, |coord P.1.spans j-x j| < D :=
    Filter.eventually_all.mpr fun j => (start_coord j) (Metric.ball_mem_nhds (x j) hD)
  let lo := min (x i) (y i)
  let hi := max (x i) (y i)
  have hwidth : hi-lo = Δ i := by
    rw [← (hmove i).1]
    exact max_sub_min_eq_abs _ _
  have hlo : 0 ≤ lo := le_min (coord_mem p i).1 (coord_mem z i).1
  have hhi : hi ≤ 7 := max_le (coord_mem p i).2 (coord_mem z i).2
  have hhi' : hi ≤ x i+D := by
    apply max_le (by linarith)
    linarith [(abs_le.mp ((hmove i).1.trans_le (hmove i).2)).2]
  have hposSum : 0 ≤ ∑ j ∈ left i,Δ j := Finset.sum_nonneg fun j _ => hΔ j
  have hwidth' : 0 < Δ i := by
    by_contra! he
    nlinarith only [hdominant, mul_nonneg hB hD.le, mul_nonneg hL.le hposSum,
      mul_nonpos_of_nonneg_of_nonpos hL.le he]
  -- Trim a fixed fraction of the travel. Two endpoint margins and the
  -- errors at all the clocks together cost exactly L * Δ i / 14.
  let m : ℝ := Fintype.card (End q)
  let ε := Δ i / (14*(1+2*m))
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hden : 0 < 14*(1+2*m) := by positivity
  have hε : 0 < ε := div_pos hwidth' hden
  have hbudget : ε*(14*(1+2*m)) = Δ i := div_mul_cancel₀ _ hden.ne'
  have hsmall : ε < Δ i/2 := by nlinarith [mul_nonneg hε.le hm]
  obtain ⟨a,hal,hau⟩ := exists_rat_btwn (show lo < lo+ε by linarith)
  obtain ⟨b,hbl,hbu⟩ := exists_rat_btwn (show hi-ε < hi by linarith)
  let J : Request := ⟨a,b,x i+4*D,ε,by linarith,by linarith,by linarith,by linarith,hε⟩
  have hmin := (start_coord i).min (end_coord i)
  have hmax := (start_coord i).max (end_coord i)
  have hlow : ∀ᶠ P : Pair in 𝓝 (p,z), min (coord P.1.spans i) (coord P.2.spans i) < J.lo :=
    hmin.eventually_lt tendsto_const_nhds hal
  have hhigh : ∀ᶠ P : Pair in 𝓝 (p,z), J.hi < max (coord P.1.spans i) (coord P.2.spans i) :=
    tendsto_const_nhds.eventually_lt hmax hbu
  let C (A : Pair) := bnd*D+3*L*(∑ j ∈ left i,(advance A.2.spans j-advance A.1.spans j))
    +2*Fintype.card (End q)*L*ε
  have hcont : Tendsto C (𝓝 (p,z)) (𝓝 (C (p,z))) := by
    apply Tendsto.add _ tendsto_const_nhds
    apply Tendsto.add tendsto_const_nhds
    apply tendsto_const_nhds.mul (tendsto_finsetSum _ fun j _ => ?_)
    exact (((continuous_advance j).comp continuous_snd).sub ((continuous_advance j).comp continuous_fst)).tendsto _
  have deficit : C (p,z) < L/2*(J.hi-J.lo) := by
    change bnd*D+3*L*(∑ j ∈ left i,Δ j)+2*m*L*ε < L/2*((b:ℝ)-(a:ℝ))
    apply lt_of_lt_of_le (b := L/2*((hi-ε)-(lo+ε))) ?_ (mul_le_mul_of_nonneg_left
      (sub_le_sub hbl.le hau.le) (by positivity))
    rw [show (hi-ε)-(lo+ε) = Δ i-2*ε by linarith]
    linarith only [hdominant, congrArg (L * ·) hbudget]
  let need := L/2*(J.hi-J.lo)
  let cut := (need+C (p,z))/2
  have hcut : C (p,z) < cut := by dsimp only [cut,need]; linarith only [deficit]
  have hroom : cut < need := by dsimp only [cut,need]; linarith only [deficit]
  let U : Set Pair := {P | (∀ j, |coord P.1.spans j-x j| < D) ∧
    min (coord P.1.spans i) (coord P.2.spans i) < J.lo ∧
    J.hi < max (coord P.1.spans i) (coord P.2.spans i) ∧ C P < cut}
  refine ⟨J,⟨⟨a,rfl⟩,⟨b,rfl⟩⟩,U,hnear.and (hlow.and (hhigh.and (hcont.eventually_lt tendsto_const_nhds hcut))), ?_⟩
  intro Z hanchors hZ hp
  obtain ⟨n,samples,tail⟩ := hp
  let e := (need-cut)/(4*((n:ℝ)+1))
  have hden : 0 < 4*((n:ℝ)+1) := by positivity
  have he : 0 < e := div_pos (sub_pos.mpr hroom) hden
  have hbudget' : e*(4*((n:ℝ)+1)) = need-cut := div_mul_cancel₀ _ hden.ne'
  refine ⟨e,he, ?_⟩
  rintro p' z' ⟨hn,hl,hh,hcost⟩ H W ha hb' residual
  let a : Icc s t := ⟨s,le_rfl,hst.le⟩
  let b : Icc s t := ⟨t,hst.le,le_rfl⟩
  have hf (j : End q) (hj : j ≠ i) (hl' : j ∉ left i) (u : Icc s t) :
      J.right ≤ coord (W.spans u) j := by
    have horder : ¬ x j < x i := fun h => hl' (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    have hsep := wide_distance hw i j hj.symm
    change x i+32*D < x j ∨ x j+32*D < x i at hsep
    have hr := travel_window W hst.le u j
    change |coord (W.spans u) j-coord (W.spans a) j| ≤ _ at hr
    rw [ha] at hr
    change |_-_| ≤ D at hr
    change x i+4*D ≤ _
    rcases hsep with hl | hl <;> linarith [(abs_lt.mp (hn j)).1,(abs_le.mp hr).1]
  have hcoverage : Icc J.lo J.hi ⊆ Icc (min (coord (W.spans a) i) (coord (W.spans b) i))
      (max (coord (W.spans a) i) (coord (W.spans b) i)) := by
    rw [ha,hb']; exact Icc_subset_Icc hl.le hh.le
  have sub := wave.sample_window_approx Z hanchors W hst.le hL.le hB hb hZ i (left i) J
    n samples tail hf hcoverage e he.le residual
  change need ≤ bnd*D+3*L*(∑ j ∈ left i,(advance (W.spans b) j-advance (W.spans a) j))+
    2*Fintype.card (End q)*L*J.tol+2*(n:ℝ)*e at sub
  rw [ha,hb'] at sub
  change need ≤ C (p',z') + _ at sub
  change C (p',z') < cut at hcost
  nlinarith only [sub,hcost,hbudget',mul_nonneg (Nat.cast_nonneg n) he.le,he]

theorem WaveFamily.local_test {q : ℕ} {L bnd : ℝ} {B : PlanePath}
    {anchors : Finset ℝ} {R : Finset ℝ → PlanePath} (wave : WaveFamily L anchors R)
    (hL : 0 < L) (hB : 0 ≤ bnd) (hbig : 2*8^(Fintype.card (End q))*bnd < L)
    (hb : ∀ x ∈ Icc (0:ℝ) 7, ∀ y ∈ Icc 0 7, ‖B x-B y‖ ≤ bnd*|x-y|)
    {s t : ℝ} (hst : s < t) (p z : Layout 7 q) (hw : Wide p (32*(t-s)))
    (hsub : cover z.spans ⊆ cover p.spans) (hmass : mass p.spans-mass z.spans = t-s) :
    ∃ J : Request, ∃ U ∈ 𝓝 (p,z), ∀ Z : Finset ℝ, anchors ⊆ Z →
      (∀ x ∈ Icc (0:ℝ) 7, tooth Z x ≤ 1) → Passes (tooth Z) J →
      ∃ e > (0:ℝ), ∀ p' z' : Layout 7 q, (p',z') ∈ U →
        ∀ {H : PlanePath} (W : StableEnds H q s t),
          W.spans ⟨s,le_rfl,hst.le⟩ = p'.spans → W.spans ⟨t,hst.le,le_rfl⟩ = z'.spans →
          ¬ (∀ u, ‖displacement (fun x => B x+R Z x) (W.spans u)‖ ≤ e) := by
  obtain ⟨J,_,h⟩ := wave.local_test_rational hL hB hbig hb hst p z hw hsub hmass
  exact ⟨J,h⟩

end WellNestedWordProblem.MCFG.FiniteRank

import Marsh.GeometrySetup

/-! Compactness on a fixed radial curve from uniformly approximating grid
walks. A long return controls its discretization error relative to its
parameter length. A row with at most one tile needs only absolute error. -/

namespace Marsh.GridLimit

open Set Filter EqualChordMass DyadicEqualChords RadiusPerturbations TypedCompactness
open GeometricInduction
open scoped Topology BigOperators

theorem background_chord_lower {Q η r} (profile : Profile Q η r) (I : Endpoints)
    (bounds : 0 ≤ I.1 ∧ I.2 ≤ 2) (pos : I.1 ≤ I.2) (short : span I ≤ 1/2) :
    2 * span I ≤ ‖chord (background r) I‖ := by
  have rad (x : ℝ) (hx : x ∈ Icc 0 2) : 1 ≤ liftRadius r x := by
    rw [lift_eq]; exact profile.positive _ (wrap_mem hx)
  have angle : 2*Real.pi*(I.2-I.1) ≤ Real.pi := by
    dsimp [span] at short
    nlinarith only [mul_le_mul_of_nonneg_left short Real.pi_pos.le]
  have h := radial_chord_lower (by positivity : 0 < 2*Real.pi) pos angle
    (rad _ ⟨bounds.1,pos.trans bounds.2⟩) (rad _ ⟨bounds.1.trans pos,bounds.2⟩)
  simpa [span,chord,background,Real.pi_ne_zero] using h

theorem profile_nonneg {Q η r} (profile : Profile Q η r) : 0 ≤ Q ∧ 0 ≤ η := by
  have h := profile.lip 0 ⟨le_rfl,zero_le_one⟩ 1 ⟨zero_le_one,le_rfl⟩ zero_le_one
  have η₀ := profile.positive 0 ⟨le_rfl,zero_le_one⟩
  have η₁ := profile.upper 0 ⟨le_rfl,zero_le_one⟩
  exact ⟨by simpa [profile.ends] using h,by linarith⟩

/-- Small labelled grid chords have vanishing total width, even when the
row alternates between a single exceptional tile and a family of long
returns. The arbitrary values assigned to empty rows have no effect. -/
theorem grid_micro {Q η r} (profile : Profile Q η r)
    (A : ℕ → Packing 2) (v : ℕ → Endpoints) (err e : ℕ → ℝ)
    (hv : Tendsto v atTop (𝓝 0)) (herr : Tendsto err atTop (𝓝 0))
    (he : Tendsto e atTop (𝓝 0)) (err₀ : ∀ n, 0 ≤ err n) (e₀ : ∀ n, 0 ≤ e n)
    (starts : ∀ n I, I ∈ (A n).tiles → I.1 ≤ 1)
    (short : ∀ n I, I ∈ (A n).tiles → span I ≤ 1/2)
    (approx : ∀ n I, I ∈ (A n).tiles → ‖chord (background r) I-v n‖ ≤ 2*err n)
    (rows : ∀ n, (A n).tiles.card ≤ 1 ∨ ∀ I ∈ (A n).tiles, 2*err n ≤ e n*span I) :
    Tendsto (fun n => (A n).mass) atTop (𝓝 0) := by
  classical
  let good n := 1 < (A n).tiles.card ∧ e n ≤ 1/2
  let B n := (A n).select (fun _ => good n)
  let d n := min (e n) (1/2)
  let w (n : ℕ) : Endpoints := if v n = 0 then (1/((n:ℝ)+1),0) else v n
  have hw : Tendsto w atTop (𝓝 0) := by
    apply Tendsto.if' _ hv
    exact tendsto_one_div_add_atTop_nhds_zero_nat.prodMk_nhds tendsto_const_nhds
  have wne n : w n ≠ 0 := by
    by_cases hz : v n = 0
    · simp [w,hz,Prod.ext_iff]; positivity
    · simp [w,hz]
  have hd : Tendsto d atTop (𝓝 0) := by
    simpa [d] using he.min (tendsto_const_nhds (x := (1/2:ℝ)))
  have lower n I (hi : I ∈ (A n).tiles) : 2*span I ≤ ‖chord (background r) I‖ :=
    background_chord_lower profile I ((A n).within I hi) ((A n).positive I hi).le (short n I hi)
  have leval n I (hi : I ∈ (A n).tiles) : 2*span I ≤ ‖v n‖+2*err n := by
    have triangle := norm_sub_norm_le (chord (background r) I) (v n)
    linarith only [lower n I hi,approx n I hi,triangle]
  obtain ⟨pieces⟩ := profile.affine
  obtain ⟨hQ,hη⟩ := profile_nonneg profile
  have lb : Tendsto (fun n => (B n).mass) atTop (𝓝 0) := by
    apply approximate_circle_chords_along pieces (by linarith : 0 ≤ 1+η) hQ (L := 0) le_rfl
      profile.positive (fun _ hx => profile.abs_upper hx) profile.lip id tendsto_id B w d
      hw wne hd (fun n => le_min (e₀ n) (by norm_num)) (fun n => min_le_right ..)
      (fun n I hi => starts n I (Packing.mem_select.mp hi).1)
      (fun n I hi => short n I (Packing.mem_select.mp hi).1)
    intro n I hi
    obtain ⟨mem,large,small⟩ := Packing.mem_select.mp hi
    have er := (rows n).resolve_left (Nat.not_le_of_gt large) I mem
    have hspan : 0 < span I := sub_pos.mpr ((A n).positive I mem)
    have bound : span I ≤ ‖v n‖ := by
      have dsmall := mul_le_mul_of_nonneg_right small hspan.le
      linarith [leval n I mem]
    have ne : v n ≠ 0 := norm_pos_iff.mp (hspan.trans_le bound)
    have de : d n = e n := min_eq_left small
    rw [de]
    simpa [chord,background,w,ne] using
      (approx n I mem).trans (er.trans (mul_le_mul_of_nonneg_left bound (e₀ n)))
  have along : ∀ᶠ n in atTop, (A n).mass ≤ (B n).mass+(‖v n‖+2*err n) := by
    filter_upwards [he.eventually_le_const (by norm_num : (0:ℝ)<1/2)] with n small
    by_cases large : 1 < (A n).tiles.card
    · have eq : (B n).mass = (A n).mass := by
        have chosen : good n := ⟨large,small⟩
        simp [B,Packing.mass,Packing.select,chosen]
      rw [eq]
      obtain ⟨I,hi⟩ := Finset.card_pos.mp (by omega : 0 < (A n).tiles.card)
      have h := (leval n I hi)
      have pos : 0 < span I := sub_pos.mpr ((A n).positive I hi)
      linarith
    · have singleton : (A n).tiles.card ≤ 1 := Nat.le_of_not_gt large
      by_cases occ : (A n).tiles.Nonempty
      · obtain ⟨I,hi⟩ := occ
        have eq : (A n).tiles = {I} := Finset.eq_singleton_iff_unique_mem.mpr
          ⟨hi,fun J hJ => Finset.card_le_one.mp singleton _ hJ _ hi⟩
        have len : (A n).mass = span I := by simp [Packing.mass,eq,span]
        have pos : 0 < span I := sub_pos.mpr ((A n).positive I hi)
        linarith [leval n I hi,(B n).mass_nonneg]
      · have eq : (A n).mass = 0 := by
          simp [Packing.mass,Finset.not_nonempty_iff_eq_empty.mp occ]
        linarith [(B n).mass_nonneg,norm_nonneg (v n),err₀ n]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using lb.add (hv.norm.add (herr.const_mul 2)))
    (Eventually.of_forall fun n => (A n).mass_nonneg) along


theorem uniform_point_limit {Q η r} (profile : Profile Q η r) (G : ℕ → ℝ → Endpoints)
    (err : ℕ → ℝ) (herr : Tendsto err atTop (𝓝 0))
    (approx : ∀ n x, x ∈ Icc 0 2 → ‖G n x-background r x‖ ≤ err n)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) {x : ℕ → ℝ} {y : ℝ}
    (hx : ∀ n, x n ∈ Icc 0 2) (lim : Tendsto x atTop (𝓝 y)) :
    Tendsto (fun n => G (N n) (x n)) atTop (𝓝 (background r y)) := by
  obtain ⟨hQ,hη⟩ := profile_nonneg profile
  obtain ⟨K,_,lip⟩ := lifted_uniform_lip (by linarith : 0 ≤ 1+η) hQ (L := 0) le_rfl
    profile.ends (fun _ hx => profile.abs_upper hx) profile.lip
  have bg (a b : ℝ) (ha : a ∈ Icc 0 2) (hb : b ∈ Icc 0 2) (hab : a ≤ b) :
      ‖background r b-background r a‖ ≤ K*(b-a) := by
    simpa [perturbed,background] using lip 0 a ha b hb hab
  have hy := isClosed_Icc.mem_of_tendsto lim (Eventually.of_forall hx)
  have delta (n) : ‖background r (x n)-background r y‖ ≤ K*|x n-y| := by
    rcases le_total y (x n) with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact bg y _ hy (hx n) h
    · rw [abs_of_nonpos (sub_nonpos.mpr h),norm_sub_rev,neg_sub]
      exact bg _ y (hx n) hy h
  have z : Tendsto (fun n => |x n-y|) atTop (𝓝 0) := by simpa using (lim.sub_const y).abs
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (herr.comp hN).add (z.const_mul K)) (fun _ => norm_nonneg _)
  intro n
  apply (norm_sub_le_norm_sub_add_norm_sub _ (background r (x n)) _).trans
  exact add_le_add (approx _ _ (hx n)) (delta n)

theorem grid_chord_error {Q η r} (_profile : Profile Q η r) (G : ℕ → ℝ → Endpoints) (err : ℕ → ℝ)
    (approx : ∀ n x, x ∈ Icc 0 2 → ‖G n x-background r x‖ ≤ err n)
    (n : ℕ) (I : Endpoints) (bounds : 0 ≤ I.1 ∧ I.2 ≤ 2) (pos : I.1 ≤ I.2) :
    ‖chord (background r) I-chord (G n) I‖ ≤ 2*err n := by
  have h₁ := approx n _ ⟨bounds.1,pos.trans bounds.2⟩
  have h₂ := approx n _ ⟨bounds.1.trans pos,bounds.2⟩
  have eq : chord (background r) I-chord (G n) I =
      (G n I.1-background r I.1)-(G n I.2-background r I.2) := by dsimp [chord]; abel
  rw [eq]
  linarith only [norm_sub_le (G n I.1-background r I.1) (G n I.2-background r I.2),h₁,h₂]

/-- A chain of finite grid-walk snapshots gives an exact chain on the
limiting radial curve. The supplied masses and residuals belong to the
snapshots, and may vary from grid to grid. The upper chord bound is
required only at actual occupied grid intervals. -/
theorem grid_limit_chain {Q η r} (profile : Profile Q η r) {T : ℝ} {q : ℕ}
    (G : ℕ → ℝ → Endpoints) (err e : ℕ → ℝ) (herr : Tendsto err atTop (𝓝 0))
    (he : Tendsto e atTop (𝓝 0)) (e₀ : ∀ n, 0 ≤ e n)
    (approx : ∀ n x, x ∈ Icc 0 2 → ‖G n x-background r x‖ ≤ err n)
    (times : ℕ → Observation T → ℝ) (residual : ℕ → Observation T → Endpoints)
    (htimes : ∀ t, Tendsto (fun n => times n t) atTop (𝓝 (time t)))
    (hres : ∀ t, Tendsto (fun n => residual n t) atTop (𝓝 0))
    (snap : ∀ n t, Configuration q shifts (G n) (times n t) (residual n t))
    (K : ℝ) (hK : 0 ≤ K)
    (lip : ∀ n t i I, I ∈ ((snap n t).row i).tiles → ‖chord (G n) I‖ ≤ K*span I)
    (rows : ∀ n t i, ((snap n t).row i).tiles.card ≤ 1 ∨
      ∀ I ∈ ((snap n t).row i).tiles, 2*err n ≤ e n*span I)
    (nested : ∀ s t, time s < time t → ∀ᶠ n in atTop, Nested (snap n s) (snap n t)) :
    HasChain q T (background r) := by
  classical
  let A (n t) : Configuration q shifts (G n) (times n t) (residual n t) := {
    snap n t with
    value := fun i => if ((snap n t).row i).tiles.Nonempty then (snap n t).value i else 0
    common := by
      intro i I hI
      simpa [show ((snap n t).row i).tiles.Nonempty from ⟨I,hI⟩] using (snap n t).common i I hI
  }
  have bound n t i : ‖(A n t).value i‖ ≤ K*(1/2) := by
    by_cases occ : ((A n t).row i).tiles.Nonempty
    · obtain ⟨I,hi⟩ := occ
      rw [← (A n t).common _ _ hi]
      exact (lip _ _ _ I hi).trans (mul_le_mul_of_nonneg_left ((A n t).short i I hi) hK)
    · change ¬ ((snap n t).row i).tiles.Nonempty at occ
      simp [A,occ,hK]
  have err₀ n : 0 ≤ err n := (norm_nonneg _).trans (approx n 0 ⟨le_rfl,by norm_num⟩)
  obtain ⟨a,_,_,_,hnest⟩ := limit_chain shifts zero_mem_shifts time times htimes
    (fun s t => time s < time t) G (background r) A hK bound lip
    (fun N hN p I hp lim => by
      have hi := uniform_point_limit profile G err herr approx N hN
        (x := fun n => (p n).2) (fun n => ⟨(hp n).1.trans (hp n).2.1,(hp n).2.2⟩)
        ((continuous_snd.tendsto I).comp lim)
      have lo := uniform_point_limit profile G err herr approx N hN
        (x := fun n => (p n).1) (fun n => ⟨(hp n).1,(hp n).2.1.trans (hp n).2.2⟩)
        ((continuous_fst.tendsto I).comp lim)
      exact hi.sub lo)
    (fun N hN t i hz => by
      apply grid_micro profile (fun n => (A (N n) t).row i) (fun n => (A (N n) t).value i)
        (err ∘ N) (e ∘ N) hz (herr.comp hN.tendsto_atTop) (he.comp hN.tendsto_atTop)
        (fun n => err₀ (N n)) (fun n => e₀ (N n)) (fun n => (A (N n) t).start i)
        (fun n => (A (N n) t).short i) _ (fun n => rows (N n) t i)
      intro n I hi
      rw [← (A (N n) t).common _ _ hi]
      exact grid_chord_error profile G err approx (N n) I (((A (N n) t).row i).within I hi)
        (((A (N n) t).row i).positive I hi).le) nested hres
  exact ⟨a,hnest⟩

#print axioms grid_limit_chain

end Marsh.GridLimit

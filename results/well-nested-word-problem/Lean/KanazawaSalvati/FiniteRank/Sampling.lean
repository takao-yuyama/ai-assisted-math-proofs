import KanazawaSalvati.FiniteRank.Window
import KanazawaSalvati.FiniteRank.Waves
import KanazawaSalvati.FiniteRank.Circle

namespace WellNestedWordProblem.MCFG.FiniteRank

open WellNestedWordProblem.MCFG.RankThree Set BigOperators

theorem Samples.pos {f a b n} (h : Samples f a b n) : 0 < n := by
  induction h with
  | edge => decide
  | join => omega

/-- Telescope the cost on the partition. The partition may be read in
either direction by the selected clock. -/
theorem Samples.pay {f a b n} (h : Samples f a b n) (P : ℝ → ℝ) (k e : ℝ)
    (hm : MonotoneOn P (Icc a b) ∨ AntitoneOn P (Icc a b))
    (hd : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → (f x = 0 ∨ f y = 0) →
      k*|f y-f x| ≤ |P y-P x|+e) :
    k*(b-a) ≤ |P b-P a|+n*e := by
  induction h with
  | edge hab hz hv =>
    simpa [hv] using hd _ (left_mem_Icc.mpr hab) _ (right_mem_Icc.mpr hab) hab hz
  | @join a b c m n hab hbc _ _ ih jh =>
    have subl := Icc_subset_Icc (a₁ := a) le_rfl hbc
    have subr := Icc_subset_Icc hab (b₂ := c) le_rfl
    have hl := ih (hm.imp (fun h => h.mono subl) (fun h => h.mono subl))
      (fun x hx y hy => hd x (subl hx) y (subl hy))
    have hr := jh (hm.imp (fun h => h.mono subr) (fun h => h.mono subr))
      (fun x hx y hy => hd x (subr hx) y (subr hy))
    have ha := left_mem_Icc.mpr (hab.trans hbc)
    have hb : b ∈ Icc a c := ⟨hab,hbc⟩
    have hc := right_mem_Icc.mpr (hab.trans hbc)
    push_cast
    rcases hm with hm | hm
    · rw [abs_of_nonneg (sub_nonneg.mpr (hm ha hb hab))] at hl
      rw [abs_of_nonneg (sub_nonneg.mpr (hm hb hc hbc))] at hr
      rw [abs_of_nonneg (sub_nonneg.mpr (hm ha hc (hab.trans hbc)))]
      linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr (hm ha hb hab))] at hl
      rw [abs_of_nonpos (sub_nonpos.mpr (hm hb hc hbc))] at hr
      rw [abs_of_nonpos (sub_nonpos.mpr (hm ha hc (hab.trans hbc)))]
      linarith

theorem between_clock {a b : ℝ} (hab : a ≤ b) (e : Icc a b → ℝ) (hc : Continuous e)
    (hm : Monotone e ∨ Antitone e) {l u : ℝ}
    (hh : Icc l u ⊆ Icc (min (e ⟨a,le_rfl,hab⟩) (e ⟨b,hab,le_rfl⟩))
      (max (e ⟨a,le_rfl,hab⟩) (e ⟨b,hab,le_rfl⟩))) :
    ∃ p : ℝ → Icc a b, (∀ x ∈ Icc l u, e (p x) = x) ∧
      (MonotoneOn p (Icc l u) ∨ AntitoneOn p (Icc l u)) := by
  classical
  let proj := projIcc a b hab
  have hcont : Continuous (e ∘ proj) := hc.comp continuous_projIcc
  have h₁ : proj a = ⟨a,le_rfl,hab⟩ := projIcc_of_mem hab ⟨le_rfl,hab⟩
  have h₂ : proj b = ⟨b,hab,le_rfl⟩ := projIcc_of_mem hab ⟨hab,le_rfl⟩
  have inv (x : ℝ) (hx : x ∈ Icc l u) : ∃ z : Icc a b, e z = x := by
    have h := hh hx
    rw [← h₁,← h₂] at h
    rcases le_total (e (proj a)) (e (proj b)) with he | he
    · rw [min_eq_left he,max_eq_right he] at h
      obtain ⟨z,_,hz⟩ := intermediate_value_Icc hab hcont.continuousOn h
      exact ⟨proj z,hz⟩
    · rw [min_eq_right he,max_eq_left he] at h
      obtain ⟨z,_,hz⟩ := intermediate_value_Icc' hab hcont.continuousOn h
      exact ⟨proj z,hz⟩
  let p (x : ℝ) := if h : x ∈ Icc l u then (inv x h).choose else ⟨a,le_rfl,hab⟩
  have hp (x) (hx : x ∈ Icc l u) : e (p x) = x := by
    dsimp only [p]; rw [dite_eq_left hx]; exact (inv x hx).choose_spec
  refine ⟨p,hp,?_⟩
  rcases hm with hm | hm
  · left
    intro x hx y hy hxy
    rcases hxy.eq_or_lt with rfl | hxy
    · rfl
    · exact le_of_not_gt fun h => hxy.not_ge (by simpa [hp x hx,hp y hy] using hm h.le)
  · right
    intro x hx y hy hxy
    rcases hxy.eq_or_lt with rfl | hxy
    · rfl
    · exact le_of_not_gt fun h => hxy.not_ge (by simpa [hp x hx,hp y hy] using hm h.le)

private def sign (b : Bool) (x : Plane) := if b then x else -x

private theorem one_term {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b z : ι → Plane) (i : ι) {e : ℝ} (h : ‖(∑ j, b j)+(∑ j, z j)‖ ≤ e) :
    ‖z i‖ ≤ (∑ j, ‖b j‖)+(∑ j ∈ Finset.univ.erase i, ‖z j‖)+e := by
  have he := Finset.sum_erase_add (s := Finset.univ) z (Finset.mem_univ i)
  have heq : z i = ((∑ j,b j)+(∑ j,z j))-((∑ j,b j)+∑ j ∈ Finset.univ.erase i,z j) := by
    rw [← he]; abel
  calc ‖z i‖ ≤ ‖(∑ j,b j)+(∑ j,z j)‖ + ‖(∑ j,b j)+∑ j ∈ Finset.univ.erase i,z j‖ :=
          by rw [heq]; exact norm_sub_le _ _
       _ ≤ _ := by
          have rest := (norm_add_le (∑ j,b j) (∑ j ∈ Finset.univ.erase i,z j)).trans
            (add_le_add (norm_sum_le _ _) (norm_sum_le _ _))
          linarith

/-- The change in one ripple is charged to the base curve, the ripples at
earlier clocks, and the amplitude on the fast tail. -/
private theorem edge_cost {r : ℕ} {H B R : PlanePath} {a b e : ℝ}
    (W : StableEnds H r a b)
    (balance : ∀ u, ‖displacement (fun x => B x+R x) (W.spans u)‖ ≤ e) (i : End r) (A : Finset (End r))
    (bnd K pen : ℝ) (hpen : 0 ≤ pen) (s t : Icc a b) (hst : s ≤ t)
    (hb : ∀ j, ‖B (coord (W.spans t) j)-B (coord (W.spans s) j)‖ ≤
      bnd*(advance (W.spans t) j-advance (W.spans s) j))
    (hK : ∀ j ∈ A, ‖R (coord (W.spans t) j)-R (coord (W.spans s) j)‖ ≤
      K*(advance (W.spans t) j-advance (W.spans s) j))
    (hfast : ∀ j ≠ i, j ∉ A → ‖R (coord (W.spans t) j)-R (coord (W.spans s) j)‖ ≤ pen)
    (hKn : 0 ≤ K) :
    ‖R (coord (W.spans t) i)-R (coord (W.spans s) i)‖ ≤
      bnd*(t.val-s.val)+K*∑ j ∈ A,(advance (W.spans t) j-advance (W.spans s) j)
        +Fintype.card (End r)*pen+2*e := by
  classical
  let δ (F : PlanePath) (j : End r) := sign j.2 (F (coord (W.spans t) j)-F (coord (W.spans s) j))
  have normδ (F : PlanePath) (j : End r) : ‖δ F j‖ =
      ‖F (coord (W.spans t) j)-F (coord (W.spans s) j)‖ := by
    cases h : j.2 <;> simp only [δ,sign,h,Bool.false_eq_true,↓reduceIte,norm_neg]
  have he : (∑ j,δ B j)+(∑ j,δ R j) =
      displacement (B+R) (W.spans t)-displacement (B+R) (W.spans s) := by
    rw [← Finset.sum_add_distrib]
    have h' : ∀ j, δ B j+δ R j =
        sign j.2 ((B+R) (coord (W.spans t) j))-sign j.2 ((B+R) (coord (W.spans s) j)) := by
      intro j; cases h : j.2 <;> simp [δ,sign,h] <;> abel
    simp_rw [h']
    rw [Finset.sum_sub_distrib]
    unfold sign
    rw [sum_signed,sum_signed]
  have total : ‖(∑ j,δ B j)+(∑ j,δ R j)‖ ≤ 2*e := by
    rw [he]; exact (norm_sub_le _ _).trans ((add_le_add (balance t) (balance s)).trans_eq (two_mul e).symm)
  have hc := one_term (δ B) (δ R) i total
  simp_rw [normδ] at hc
  let D (j : End r) := advance (W.spans t) j-advance (W.spans s) j
  have hd (j : End r) : 0 ≤ D j := by
    rcases j with ⟨j,b⟩; cases b
    · exact sub_nonneg.mpr (W.ends_mono j hst)
    · exact sub_nonneg.mpr (neg_le_neg (W.ends_anti j hst))
  have hsum : ∑ j,D j = t.val-s.val := by
    simp only [D,Finset.sum_sub_distrib,sum_advance,W.mass_eq]; ring
  have hbase := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hb j)
  rw [← Finset.mul_sum,show (∑ j, (advance (W.spans t) j-advance (W.spans s) j)) = _ from hsum] at hbase
  let g (j : End r) := (if j ∈ A then K*D j else 0)+pen
  have hg (j : End r) : 0 ≤ g j := by
    dsimp [g]; split
    · exact add_nonneg (mul_nonneg hKn (hd j)) hpen
    · simpa using hpen
  have hr := Finset.sum_le_sum (s := Finset.univ.erase i) (g := g) (fun j hj => by
    by_cases h : j ∈ A
    · simpa only [g,ite_eq_left h] using (hK j h).trans (le_add_of_nonneg_right hpen)
    · simpa only [g,ite_eq_right h,zero_add] using hfast j (Finset.mem_erase.mp hj).1 h)
  have hle := hr.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
    (fun j _ _ => hg j))
  have hg_sum : ∑ j,g j = K*(∑ j ∈ A,D j)+Fintype.card (End r)*pen := by
    simp [g,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [hg_sum] at hle
  linarith

noncomputable def waveVector (L : ℝ) (Z : Finset ℝ) : PlanePath := ripple (fun x => L*tooth Z x)

theorem wave_norm {L : ℝ} (hL : 0 ≤ L) (Z : Finset ℝ) (x : ℝ) :
    ‖waveVector L Z x‖ ≤ L*tooth Z x := by
  rw [waveVector,ripple,norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hL (show 0 ≤ tooth Z x from Metric.infDist_nonneg))]
  exact (mul_le_mul_of_nonneg_left (circle_bound x) (mul_nonneg hL Metric.infDist_nonneg)).trans_eq (mul_one _)

/-- Vector perturbations needed by the sampling argument, with fixed mesh
zeros allowed at breaks in the direction of the wave. All estimates are
local to the parameter interval of the layouts. -/
structure WaveFamily (L : ℝ) (anchors : Finset ℝ) (R : Finset ℝ → PlanePath) : Prop where
  bound : ∀ {Z}, anchors ⊆ Z → ∀ x ∈ Icc (0:ℝ) 7, ‖R Z x‖ ≤ L*tooth Z x
  slow : ∀ {Z}, anchors ⊆ Z → (∀ x ∈ Icc (0:ℝ) 7, tooth Z x ≤ 1) →
    ∀ x ∈ Icc (0:ℝ) 7, ∀ y ∈ Icc (0:ℝ) 7, ‖R Z x-R Z y‖ ≤ 3*L*|x-y|
  edge : ∀ {Z}, anchors ⊆ Z → ∀ x ∈ Icc (0:ℝ) 7, ∀ y ∈ Icc (0:ℝ) 7,
    (tooth Z x = 0 ∨ tooth Z y = 0) → L/2*|tooth Z y-tooth Z x| ≤ ‖R Z y-R Z x‖

/-- A constant direction on each cell may jump at an anchor: the scalar
tooth vanishes there, so the vector perturbation still has Lipschitz constant L. -/
noncomputable def cellWave (V : PlanePath) (L : ℝ) (Z : Finset ℝ) (x : ℝ) : Plane :=
  (L*tooth Z x) • V x

theorem cellWave_norm {V : PlanePath} {L : ℝ} (hL : 0 ≤ L) (Z : Finset ℝ) {x : ℝ}
    (hx : ‖V x‖ = 1) : ‖cellWave V L Z x‖ = L*tooth Z x := by
  rw [cellWave,norm_smul,hx,mul_one,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hL (show 0 ≤ tooth Z x from Metric.infDist_nonneg))]

theorem cellWave_lip {C Z : Finset ℝ} {V : PlanePath} {L : ℝ} {domain : Set ℝ}
    (hL : 0 ≤ L) (hC : C ⊆ Z) (unit : ∀ x ∈ domain, ‖V x‖ = 1)
    (cross : ∀ x ∈ domain, ∀ y ∈ domain, x ≤ y → V x ≠ V y → ∃ c ∈ C, c ∈ Icc x y)
    {x y : ℝ} (hx : x ∈ domain) (hy : y ∈ domain) :
    ‖cellWave V L Z x-cellWave V L Z y‖ ≤ L*|x-y| := by
  wlog hxy : x ≤ y generalizing x y
  · rw [norm_sub_rev,abs_sub_comm]
    exact this hy hx (le_of_not_ge hxy)
  by_cases he : V x = V y
  · simp only [cellWave, he, ← sub_smul, ← mul_sub, norm_smul, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg hL,unit y hy,mul_one]
    exact mul_le_mul_of_nonneg_left ((tooth_lip Z).dist_le_mul x y |>.trans_eq (one_mul _)) hL
  · obtain ⟨c,hc,hxc,hcy⟩ := cross x hx y hy hxy he
    have d (t : ℝ) : tooth Z t ≤ |t-c| := Metric.infDist_le_dist_of_mem (hC hc)
    have dx := d x
    have dy := d y
    rw [abs_of_nonpos (sub_nonpos.mpr hxc)] at dx
    rw [abs_of_nonneg (sub_nonneg.mpr hcy)] at dy
    refine (norm_sub_le _ _).trans ?_
    rw [cellWave_norm hL Z (unit x hx),cellWave_norm hL Z (unit y hy),
      ← mul_add,abs_of_nonpos (sub_nonpos.mpr hxy)]
    exact mul_le_mul_of_nonneg_left (by linarith) hL

theorem cellWave_family {C : Finset ℝ} {V : PlanePath} {L : ℝ} (hL : 0 ≤ L)
    (unit : ∀ x ∈ Icc (0:ℝ) 7, ‖V x‖ = 1)
    (cross : ∀ x ∈ Icc (0:ℝ) 7, ∀ y ∈ Icc (0:ℝ) 7,
      x ≤ y → V x ≠ V y → ∃ c ∈ C, c ∈ Icc x y) :
    WaveFamily L C (cellWave V L) where
  bound := fun {_} _ x hx => (cellWave_norm hL _ (unit x hx)).le
  slow := fun {_} hC _ x hx y hy =>
    (cellWave_lip hL hC unit cross hx hy).trans (by nlinarith only [mul_nonneg hL (abs_nonneg (x-y))])
  edge := by
    intro Z _ x hx y hy _
    have h := abs_norm_sub_norm_le (cellWave V L Z y) (cellWave V L Z x)
    rw [cellWave_norm hL Z (unit y hy),cellWave_norm hL Z (unit x hx),
      ← mul_sub,abs_mul,abs_of_nonneg hL] at h
    nlinarith only [h,mul_nonneg hL (abs_nonneg (tooth Z y-tooth Z x))]

/-- A slowly varying direction also suffices. Its length may vary between
one half and one, as for the Euclidean circle in the maximum norm. -/
theorem lipDirection_waveFamily {V : PlanePath} {L : ℝ} (hL : 0 ≤ L)
    (size : ∀ x ∈ Icc (0:ℝ) 7, 1/2 ≤ ‖V x‖ ∧ ‖V x‖ ≤ 1)
    (lip : ∀ x ∈ Icc (0:ℝ) 7, ∀ y ∈ Icc (0:ℝ) 7, ‖V x-V y‖ ≤ 2*|x-y|) :
    WaveFamily L ∅ (cellWave V L) := by
  have norm_eq (Z : Finset ℝ) (x : ℝ) :
      ‖cellWave V L Z x‖ = L*tooth Z x*‖V x‖ := by
    rw [cellWave,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hL (show 0 ≤ tooth Z x from Metric.infDist_nonneg))]
  refine ⟨fun {Z} _ x hx => ?_, fun {Z} _ hamp x hx y hy => ?_, fun {Z} _ x hx y hy he => ?_⟩
  · rw [norm_eq]
    exact mul_le_of_le_one_right (mul_nonneg hL Metric.infDist_nonneg) (size x hx).2
  · have ht : |tooth Z x-tooth Z y| ≤ |x-y| :=
      ((tooth_lip Z).dist_le_mul x y).trans_eq (one_mul _)
    have he : cellWave V L Z x-cellWave V L Z y =
        (L*(tooth Z x-tooth Z y)) • V x + (L*tooth Z y) • (V x-V y) := by
      unfold cellWave; module
    rw [he]
    apply (norm_add_le _ _).trans
    simp only [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg hL,
      abs_of_nonneg (show 0 ≤ tooth Z y from Metric.infDist_nonneg)]
    have ha := mul_le_mul ht (size x hx).2 (norm_nonneg _) (abs_nonneg _)
    have hb := mul_le_mul (hamp y hy) (lip x hx y hy) (norm_nonneg _) zero_le_one
    nlinarith only [mul_le_mul_of_nonneg_left ha hL,mul_le_mul_of_nonneg_left hb hL]
  · have lower (z : ℝ) (hz : z ∈ Icc 0 7) : L/2*tooth Z z ≤ ‖cellWave V L Z z‖ := by
      rw [norm_eq]
      nlinarith only [mul_le_mul_of_nonneg_left (size z hz).1 (mul_nonneg hL (show 0 ≤ tooth Z z from Metric.infDist_nonneg))]
    rcases he with he | he
    · simpa [cellWave,he,abs_of_nonneg (show 0 ≤ tooth Z y from Metric.infDist_nonneg)] using lower y hy
    · simpa [cellWave,he,abs_of_nonneg (show 0 ≤ tooth Z x from Metric.infDist_nonneg)] using lower x hx

theorem circle_waveFamily {L : ℝ} (hL : 0 ≤ L) : WaveFamily L ∅ (waveVector L) :=
  lipDirection_waveFamily (V := circle) hL (fun x _ => ⟨circle_lower x,circle_bound x⟩)
    (fun x _ y _ => circle_lip x y)

/-- Residual balance e costs at most 2e on each of the n sample edges. -/
theorem WaveFamily.sample_window_approx {r : ℕ} {a b L bnd : ℝ} {H B : PlanePath}
    {C : Finset ℝ} {R : Finset ℝ → PlanePath} (wave : WaveFamily L C R)
    (Z : Finset ℝ) (hC : C ⊆ Z)
    (W : StableEnds H r a b) (hab : a ≤ b)
    (hL : 0 ≤ L) (hB : 0 ≤ bnd)
    (hb : ∀ x ∈ Icc (0:ℝ) 7, ∀ y ∈ Icc 0 7, ‖B x-B y‖ ≤ bnd*|x-y|)
    (hamp : ∀ x ∈ Icc (0:ℝ) 7, tooth Z x ≤ 1)
    (i : End r) (A : Finset (End r)) (J : Request) (n : ℕ)
    (hpart : Samples (tooth Z) J.lo J.hi n)
    (htail : ∀ x ∈ Icc J.right 7, (n:ℝ)*tooth Z x ≤ J.tol)
    (hfast : ∀ j ≠ i, j ∉ A → ∀ t, J.right ≤ coord (W.spans t) j)
    (hcovered : Icc J.lo J.hi ⊆ Icc
      (min (coord (W.spans ⟨a,le_rfl,hab⟩) i) (coord (W.spans ⟨b,hab,le_rfl⟩) i))
      (max (coord (W.spans ⟨a,le_rfl,hab⟩) i) (coord (W.spans ⟨b,hab,le_rfl⟩) i)))
    (e : ℝ) (_he : 0 ≤ e) (balance : ∀ t, ‖displacement (fun x => B x+R Z x) (W.spans t)‖ ≤ e) :
    L/2*(J.hi-J.lo) ≤ bnd*(b-a)+3*L*(∑ j ∈ A,
      (advance (W.spans ⟨b,hab,le_rfl⟩) j-advance (W.spans ⟨a,le_rfl,hab⟩) j))+
      2*Fintype.card (End r)*L*J.tol+2*(n:ℝ)*e := by
  classical
  let T := Icc a b
  let x (t : T) (j : End r) := coord (W.spans t) j
  let v (t : T) (j : End r) := advance (W.spans t) j
  have hx (t : T) (j : End r) : x t j ∈ Icc 0 7 := by
    rcases j with ⟨j,c⟩; cases c
    · exact ⟨(W.bounds t j).1,(W.valid t j).le.trans (W.bounds t j).2⟩
    · exact ⟨(W.bounds t j).1.trans (W.valid t j).le,(W.bounds t j).2⟩
  have hv (j : End r) : Monotone (fun t => v t j) := by
    rcases j with ⟨j,c⟩; cases c
    · exact W.ends_mono j
    · exact fun _ _ h => neg_le_neg (W.ends_anti j h)
  have hdx {s t : T} (h : s ≤ t) (j : End r) : |x t j-x s j| = v t j-v s j := by
    rcases j with ⟨j,c⟩; cases c
    · exact abs_of_nonneg (sub_nonneg.mpr (W.ends_mono j h))
    · change |(W.spans t j).2-(W.spans s j).2| = -(W.spans t j).2 - -(W.spans s j).2
      rw [abs_of_nonpos (sub_nonpos.mpr (W.ends_anti j h))]; ring
  let V (t : T) := bnd*t.val + 3*L*(∑ j ∈ A,v t j)
  have hV : Monotone V := fun s t h => add_le_add (mul_le_mul_of_nonneg_left (show s.val ≤ t.val from h) hB)
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hv j h) (by positivity))
  have hn : 0 < (n:ℝ) := by exact_mod_cast hpart.pos
  let pen := 2*L*(J.tol/n)
  have hp : 0 ≤ pen := by have := J.positive; dsimp [pen]; positivity
  have hedge (s t : T) (hst : s ≤ t) :
      ‖R Z (x t i)-R Z (x s i)‖ ≤ V t-V s+(Fintype.card (End r)*pen+2*e) := by
    have hc := edge_cost W balance i A bnd (3*L) pen hp s t hst
      (fun j => (hb _ (hx t j) _ (hx s j)).trans_eq (by rw [hdx hst j]))
    have slow (j : End r) (_ : j ∈ A) : ‖R Z (x t j)-R Z (x s j)‖ ≤
        3*L*(v t j-v s j) := by
      simpa only [hdx hst j] using wave.slow hC hamp _ (hx t j) _ (hx s j)
    have fast (j : End r) (hj : j ≠ i) (hj' : j ∉ A) :
        ‖R Z (x t j)-R Z (x s j)‖ ≤ pen := by
      have hh (u : T) := htail (x u j) ⟨hfast j hj hj' u,(hx u j).2⟩
      have h' (u : T) := (wave.bound hC _ (hx u j)).trans (mul_le_mul_of_nonneg_left
        ((le_div_iff₀ hn).mpr (by simpa only [mul_comm] using hh u)) hL)
      exact (norm_sub_le _ _).trans (by dsimp [pen]; linarith [h' t,h' s])
    have hh := hc slow fast (by positivity)
    dsimp only [V]
    rw [Finset.sum_sub_distrib] at hh
    linarith
  have hcont : Continuous (fun t : T => x t i) := by
    rcases i with ⟨j,c⟩; cases c
    · exact W.continuous_lo j
    · exact W.continuous_hi j
  have hmono : Monotone (fun t : T => x t i) ∨ Antitone (fun t : T => x t i) := by
    rcases i with ⟨j,c⟩; cases c
    · exact Or.inl (W.ends_mono j)
    · exact Or.inr (W.ends_anti j)
  obtain ⟨p,hit,hpmono⟩ := between_clock hab _ hcont hmono hcovered
  have bound (s t : T) : ‖R Z (x t i)-R Z (x s i)‖ ≤
      |V t-V s|+(Fintype.card (End r)*pen+2*e) := by
    rcases le_total s t with h | h
    · simpa only [abs_of_nonneg (sub_nonneg.mpr (hV h))] using hedge s t h
    · rw [norm_sub_rev,abs_sub_comm]; simpa only [abs_of_nonneg (sub_nonneg.mpr (hV h))] using hedge t s h
  have hh := hpart.pay (V ∘ p) (L/2) (Fintype.card (End r)*pen+2*e)
    (hpmono.imp (fun h _ ha _ hb hxy => hV (h ha hb hxy)) (fun h _ ha _ hb hxy => hV (h ha hb hxy)))
    (fun y hy z hz _ hed => (wave.edge hC y ⟨J.from_zero.trans hy.1,hy.2.trans J.to_end⟩
      z ⟨J.from_zero.trans hz.1,hz.2.trans J.to_end⟩ hed).trans (by
      have h := bound (p y) (p z)
      rw [hit y hy,hit z hz] at h; exact h))
  let l : T := ⟨a,le_rfl,hab⟩
  let u : T := ⟨b,hab,le_rfl⟩
  have hlow (y) := hV (show l ≤ p y from (p y).prop.1)
  have hhigh (y) := hV (show p y ≤ u from (p y).prop.2)
  have hcost : |V (p J.hi)-V (p J.lo)| ≤ V u-V l :=
    abs_le.mpr ⟨by linarith [hlow J.hi,hhigh J.lo],by linarith [hlow J.lo,hhigh J.hi]⟩
  have he : (n:ℝ)*(Fintype.card (End r)*pen+2*e) = 2*Fintype.card (End r)*L*J.tol+2*(n:ℝ)*e := by
    dsimp [pen]; field_simp
  dsimp only [Function.comp_apply] at hh
  rw [he] at hh
  apply hh.trans
  rw [Finset.sum_sub_distrib]
  dsimp only [V,u,l,v] at hcost
  linarith


theorem WaveFamily.sample_window {r : ℕ} {a b L bnd : ℝ} {B : PlanePath}
    {C : Finset ℝ} {R : Finset ℝ → PlanePath} (wave : WaveFamily L C R)
    (Z : Finset ℝ) (hC : C ⊆ Z)
    (W : StableEnds (fun x => B x + R Z x) r a b) (hab : a ≤ b)
    (hL : 0 ≤ L) (hB : 0 ≤ bnd)
    (hb : ∀ x ∈ Icc (0:ℝ) 7, ∀ y ∈ Icc 0 7, ‖B x-B y‖ ≤ bnd*|x-y|)
    (hamp : ∀ x ∈ Icc (0:ℝ) 7, tooth Z x ≤ 1)
    (i : End r) (A : Finset (End r)) (J : Request) (hpass : Passes (tooth Z) J)
    (hfast : ∀ j ≠ i, j ∉ A → ∀ t, J.right ≤ coord (W.spans t) j)
    (hcovered : Icc J.lo J.hi ⊆ Icc
      (min (coord (W.spans ⟨a,le_rfl,hab⟩) i) (coord (W.spans ⟨b,hab,le_rfl⟩) i))
      (max (coord (W.spans ⟨a,le_rfl,hab⟩) i) (coord (W.spans ⟨b,hab,le_rfl⟩) i))) :
    L/2*(J.hi-J.lo) ≤ bnd*(b-a)+3*L*(∑ j ∈ A,
      (advance (W.spans ⟨b,hab,le_rfl⟩) j-advance (W.spans ⟨a,le_rfl,hab⟩) j))+
      2*Fintype.card (End r)*L*J.tol := by
  obtain ⟨n,hpart,htail⟩ := hpass
  simpa using wave.sample_window_approx Z hC W hab hL hB hb hamp i A J n hpart htail hfast
    hcovered 0 le_rfl (fun t => by simp [W.balance t])

theorem sample_window {r : ℕ} {a b L bnd : ℝ} {B : PlanePath} (Z : Finset ℝ)
    (W : StableEnds (fun x => B x + waveVector L Z x) r a b) (hab : a ≤ b)
    (hL : 0 ≤ L) (hB : 0 ≤ bnd)
    (hb : ∀ x ∈ Icc (0:ℝ) 7, ∀ y ∈ Icc 0 7, ‖B x-B y‖ ≤ bnd*|x-y|)
    (hamp : ∀ x ∈ Icc (0:ℝ) 7, tooth Z x ≤ 1)
    (i : End r) (A : Finset (End r)) (J : Request) (hpass : Passes (tooth Z) J)
    (hfast : ∀ j ≠ i, j ∉ A → ∀ t, J.right ≤ coord (W.spans t) j)
    (hcovered : Icc J.lo J.hi ⊆ Icc
      (min (coord (W.spans ⟨a,le_rfl,hab⟩) i) (coord (W.spans ⟨b,hab,le_rfl⟩) i))
      (max (coord (W.spans ⟨a,le_rfl,hab⟩) i) (coord (W.spans ⟨b,hab,le_rfl⟩) i))) :
    L/2*(J.hi-J.lo) ≤ bnd*(b-a)+3*L*(∑ j ∈ A,
      (advance (W.spans ⟨b,hab,le_rfl⟩) j-advance (W.spans ⟨a,le_rfl,hab⟩) j))+
      2*Fintype.card (End r)*L*J.tol := by
  exact (circle_waveFamily hL).sample_window Z (Finset.empty_subset _) W hab hL hB hb hamp i A J
    hpass hfast hcovered

end WellNestedWordProblem.MCFG.FiniteRank

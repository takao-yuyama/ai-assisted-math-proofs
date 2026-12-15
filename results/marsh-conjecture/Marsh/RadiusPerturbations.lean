import Marsh.TypeCollapse

/-!
# The radius class used in the induction

All geometric constructions use one period. An affine formula is supplied
locally away from finitely many breakpoints, and the two period endpoints
agree. The graded triangular perturbations have the same property.
-/

namespace Marsh.RadiusPerturbations

open Set Filter MeasureTheory
open scoped Topology
open EqualChordMass DyadicEqualChords WeightedClock.Dyadic

noncomputable def arms {P : ℝ} (Z : TentMesh P) : Finset (ℝ × ℝ) :=
  Z.cells.biUnion fun J => {(1,-J.1),(-1,J.2)}

theorem local_arm {P : ℝ} (Z : TentMesh P) :
    ∀ᵐ x : ℝ, x ∈ Icc 0 P → ∃ v ∈ arms Z, ∀ᶠ y in 𝓝 x, Z.wave y = v.1*y+v.2 := by
  have avoid : ∀ᵐ x : ℝ, ∀ J ∈ Z.cells, x ≠ J.1 ∧ x ≠ J.2 ∧ x ≠ (J.1+J.2)/2 :=
    Z.cells.eventually_all.mpr fun J _ =>
      (volume.ae_ne J.1).and ((volume.ae_ne J.2).and (volume.ae_ne ((J.1+J.2)/2)))
  filter_upwards [avoid] with x h hx
  obtain ⟨J,hJ,hl,hr⟩ := Z.contains x hx
  obtain ⟨h₁,h₂,h₃⟩ := h _ hJ
  have left := hl.lt_of_ne h₁.symm
  have right := hr.lt_of_ne h₂
  by_cases hm : x ≤ (J.1+J.2)/2
  · refine ⟨(1,-J.1),Finset.mem_biUnion.mpr ⟨J,hJ,by simp⟩,?_⟩
    filter_upwards [Ioo_mem_nhds left (hm.lt_of_ne h₃)] with y hy
    have hy' : y ∈ Icc J.1 J.2 := ⟨hy.1.le,by linarith [hy.2]⟩
    rw [Z.tent _ hJ y hy',min_eq_left (by linarith [hy.2])]
    simp; ring
  · refine ⟨(-1,J.2),Finset.mem_biUnion.mpr ⟨J,hJ,by simp⟩,?_⟩
    filter_upwards [Ioo_mem_nhds (lt_of_not_ge hm) right] with y hy
    have hy' : y ∈ Icc J.1 J.2 := ⟨by linarith [hy.1],hy.2.le⟩
    rw [Z.tent _ hJ y hy',min_eq_right (by linarith [hy.1])]
    simp; ring

/-- Addition of one layer produces another finite collection of affine
formulas, regardless of whether a base breakpoint coincides with a knot. -/
noncomputable def addWave {P L : ℝ} {r : ℝ → ℝ} (pieces : AffinePieces P r)
    (Z : TentMesh P) (hL : 0 ≤ L) (positive : ∀ t ∈ Icc 0 P, 0 < r t) :
    AffinePieces P (fun t => r t+L*Z.wave t) := by
  classical
  let blend (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ × ℝ :=
    (p.1.1+L*p.2.1, p.1.2+L*p.2.2)
  let S := ((pieces.formulas ×ˢ arms Z).image blend).filter (fun p => p.1 ≠ 0 ∨ p.2 ≠ 0)
  refine ⟨S,fun p hp => (Finset.mem_filter.mp hp).2,?_⟩
  filter_upwards [pieces.local_eq,local_arm Z] with x hr hw hx
  obtain ⟨h,hh,hEq⟩ := hr hx
  obtain ⟨k,hk,kEq⟩ := hw hx
  have loc : ∀ᶠ y in 𝓝 x, r y+L*Z.wave y = (blend (h,k)).1*y+(blend (h,k)).2 := by
    filter_upwards [hEq,kEq] with y e₁ e₂
    rw [e₁,e₂]; dsimp [blend]; ring
  have hn : (blend (h,k)).1 ≠ 0 ∨ (blend (h,k)).2 ≠ 0 := by
    by_contra! z
    have he := loc.self_of_nhds
    rw [z.1,z.2,zero_mul,zero_add] at he
    have hp := positive x hx
    linarith [mul_nonneg hL (Z.nonneg hx)]
  exact ⟨blend (h,k), Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨hh,hk⟩),hn⟩,loc⟩

/-- One-period form of the finite-piecewise-affine radius hypotheses. -/
structure Profile (Q η : ℝ) (r : ℝ → ℝ) : Prop where
  affine : Nonempty (AffinePieces 1 r)
  ends : r 1 = r 0
  positive : ∀ x ∈ Icc 0 1, 1 ≤ r x
  upper : ∀ x ∈ Icc 0 1, r x ≤ 1+η
  lip : ∀ a ∈ Icc 0 1, ∀ b ∈ Icc 0 1, a ≤ b → |r b-r a| ≤ Q*(b-a)

theorem Profile.constant {η : ℝ} (hη : 0 ≤ η) : Profile 0 η (fun _ => 1) where
  affine := ⟨{ formulas := {(0,1)}
               nontrivial := by simp
               local_eq := by simp }⟩
  ends := rfl
  positive := by simp
  upper := by simp [hη]
  lip := by simp

theorem Profile.abs_upper {Q η r} (h : Profile Q η r) {x} (hx : x ∈ Icc 0 1) : |r x| ≤ 1+η := by
  rw [abs_of_nonneg (zero_le_one.trans (h.positive x hx))]
  exact h.upper x hx

noncomputable def newRadius (r : ℝ → ℝ) (L : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  r t+L*height (n+1) t

theorem background_new (r : ℝ → ℝ) (L : ℝ) (n : ℕ) :
    background (newRadius r L n) = perturbed r L n := rfl

/-- For every sufficiently fine grid the radius budget increases by at
most a prescribed amount while the Lipschitz bound increases by exactly the
chosen perturbation slope. -/
theorem Profile.eventually_new {Q η L ρ : ℝ} {r : ℝ → ℝ} (h : Profile Q η r)
    (hL : 0 ≤ L) (hρ : 0 < ρ) :
    ∀ᶠ n in atTop, Profile (Q+L) (η+ρ) (newRadius r L n) := by
  obtain ⟨base⟩ := h.affine
  have lim : Tendsto (fun n : ℕ => (2:ℝ)/(n+1 : ℕ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (2:ℝ)).comp (tendsto_add_atTop_nat 1)
  have small : Tendsto (fun n : ℕ => L*(2/(n+1 : ℕ))) atTop (𝓝 0) := by simpa using lim.const_mul L
  filter_upwards [small.eventually_lt_const hρ] with n hn
  refine ⟨⟨addWave base (mesh (n+1) (Nat.succ_pos n)) hL
    (fun x hx => zero_lt_one.trans_le (h.positive x hx))⟩,?_,?_,?_,?_⟩
  · have h0 : (0:ℝ) ∈ zerosUpTo (n+1) (n+1) := by
      simpa using (blockStart_mem (n := n+1) (Nat.zero_le (n+1)))
    have h1 : (1:ℝ) ∈ zerosUpTo (n+1) (n+1) := by
      simpa [blockStart_self (Nat.succ_pos n)] using (blockStart_mem (n := n+1) (le_refl (n+1)))
    rw [newRadius,newRadius,h.ends]
    simp [height,Metric.infDist_zero_of_mem (show 0 ∈ (zerosUpTo (n+1) (n+1) : Set ℝ) from h0),
      Metric.infDist_zero_of_mem (show 1 ∈ (zerosUpTo (n+1) (n+1) : Set ℝ) from h1)]
  · intro x hx
    exact (h.positive x hx).trans (le_add_of_nonneg_right (mul_nonneg hL (height_nonneg ..)))
  · intro x hx
    have hh := mul_le_mul_of_nonneg_left (height_small n hx) hL
    dsimp [newRadius]
    linarith [h.upper x hx]
  · intro a ha b hb hab
    have he : newRadius r L n b-newRadius r L n a = (r b-r a)+L*(height (n+1) b-height (n+1) a) := by
      dsimp [newRadius]; ring
    rw [he,add_mul]
    refine (abs_add_le ..).trans (add_le_add (h.lip a ha b hb hab) ?_)
    have lip := height_lipschitz (n+1) b a
    rw [abs_of_nonneg (sub_nonneg.mpr hab)] at lip
    rw [abs_mul,abs_of_nonneg hL]
    exact mul_le_mul_of_nonneg_left lip hL

end Marsh.RadiusPerturbations

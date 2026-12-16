import KanazawaSalvati.FiniteRank.Waves

namespace WellNestedWordProblem.MCFG.FiniteRank

open WellNestedWordProblem.MCFG.RankThree Set

/-- An affine formula on every open subinterval that meets no listed knot. -/
def AffineOff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : Set ℝ) (K : Finset ℝ) (f : ℝ → E) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, x < y → (∀ k ∈ K, k ∉ Ioo x y) →
    ∃ m b : E, ∀ t ∈ Ioo x y, f t = t • m + b

/-- A continuous function with an affine formula on every open subinterval
that contains no knot. On a closed interval continuity fixes the knot values. -/
structure PiecewiseAffineOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : Set ℝ) (f : ℝ → E) : Prop where
  continuousOn : ContinuousOn f D
  pieces : ∃ knots : Finset ℝ, AffineOff D knots f

theorem PiecewiseAffineOn.zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : Set ℝ) : PiecewiseAffineOn D (fun _ => (0:E)) :=
  ⟨continuousOn_const, ∅, fun _ _ _ _ _ _ => ⟨0,0,by simp⟩⟩

theorem AffineOff.add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set ℝ} {K J : Finset ℝ} {f g : ℝ → E} (hK : AffineOff D K f) (hJ : AffineOff D J g) :
    AffineOff D (K ∪ J) (fun x => f x + g x) := by
  intro x hx y hy hxy hnone
  obtain ⟨a,b,he⟩ := hK x hx y hy hxy fun _ hk => hnone _ (Finset.mem_union_left _ hk)
  obtain ⟨c,d,he'⟩ := hJ x hx y hy hxy fun _ hj => hnone _ (Finset.mem_union_right _ hj)
  exact ⟨a+c,b+d,fun t ht => by change f t + g t = _; rw [he t ht,he' t ht,smul_add]; abel⟩

theorem PiecewiseAffineOn.add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set ℝ} {f g : ℝ → E} (hf : PiecewiseAffineOn D f) (hg : PiecewiseAffineOn D g) :
    PiecewiseAffineOn D (fun x => f x + g x) := by
  classical
  obtain ⟨K,hK⟩ := hf.pieces
  obtain ⟨J,hJ⟩ := hg.pieces
  exact ⟨hf.continuousOn.add hg.continuousOn,K ∪ J,hK.add hJ⟩

/-- Mesh endpoints and pairwise midpoints contain all slope changes of a tooth. -/
noncomputable def toothKnots (Z : Finset ℝ) : Finset ℝ :=
  Z ∪ (Z ×ˢ Z).image (fun p => (p.1+p.2)/2)

/-- Between two successive mesh points the tooth is the minimum of the
distances to those two points. Splitting at their midpoint makes it affine. -/
theorem scaled_tooth_affineOff (L : ℝ) (Z : Finset ℝ) (h0 : 0 ∈ Z) (h7 : 7 ∈ Z) :
    AffineOff (Icc (0:ℝ) 7) (toothKnots Z) (fun t => L*tooth Z t) := by
  classical
  let mid (p : ℝ × ℝ) := (p.1+p.2)/2
  let M := (Z ×ˢ Z).image mid
  intro x hx y hy hxy clear
  change ∀ k ∈ Z ∪ M, k ∉ Ioo x y at clear
  let left := Z.filter (· ≤ x)
  let right := Z.filter (y ≤ ·)
  have hl : left.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨h0,hx.1⟩⟩
  have hr : right.Nonempty := ⟨7,Finset.mem_filter.mpr ⟨h7,hy.2⟩⟩
  let a := left.max' hl
  let b := right.min' hr
  obtain ⟨ha,hax⟩ := Finset.mem_filter.mp (left.max'_mem hl)
  obtain ⟨hb,hyb⟩ := Finset.mem_filter.mp (right.min'_mem hr)
  have sides {z} (hz : z ∈ Z) : z ≤ a ∨ b ≤ z := by
    by_cases hzx : z ≤ x
    · exact Or.inl (left.le_max' _ (Finset.mem_filter.mpr ⟨hz,hzx⟩))
    · have hyz : y ≤ z := le_of_not_gt fun hzy =>
        clear _ (Finset.mem_union_left _ hz) ⟨lt_of_not_ge hzx,hzy⟩
      exact Or.inr (right.min'_le _ (Finset.mem_filter.mpr ⟨hz,hyz⟩))
  have value (t : ℝ) (ht : t ∈ Ioo x y) : tooth Z t = min (t-a) (b-t) := by
    have hat : a ≤ t := hax.trans ht.1.le
    have htb : t ≤ b := ht.2.le.trans hyb
    apply le_antisymm
    · apply le_min
      · simpa only [tooth,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hat)] using
          (Metric.infDist_le_dist_of_mem (x := t) (s := (Z : Set ℝ)) (show a ∈ Z from ha))
      · simpa only [tooth,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr htb),neg_sub] using
          (Metric.infDist_le_dist_of_mem (x := t) (s := (Z : Set ℝ)) (show b ∈ Z from hb))
    · apply (Metric.le_infDist (show (Z : Set ℝ).Nonempty from ⟨0,h0⟩)).mpr
      intro z hz
      rw [Real.dist_eq]
      rcases sides hz with hz | hz
      · exact (min_le_left _ _).trans ((sub_le_sub_left hz t).trans (le_abs_self _))
      · exact (min_le_right _ _).trans ((sub_le_sub_right hz t).trans (by rw [abs_sub_comm t z]; exact le_abs_self _))
  have hmid : mid (a,b) ∉ Ioo x y := clear _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _
    (Finset.mk_mem_product ha hb)))
  change ¬ (x < (a+b)/2 ∧ (a+b)/2 < y) at hmid
  by_cases hs : y ≤ (a+b)/2
  · refine ⟨L,-(L*a),fun t ht => ?_⟩
    change L*tooth Z t = _
    rw [value t ht,min_eq_left (by linarith [ht.2])]
    simp only [smul_eq_mul]; ring
  · have hxmid : (a+b)/2 ≤ x := le_of_not_gt fun h => hmid ⟨h,lt_of_not_ge hs⟩
    refine ⟨-L,L*b,fun t ht => ?_⟩
    change L*tooth Z t = _
    rw [value t ht,min_eq_right (by linarith [ht.1])]
    simp only [smul_eq_mul]; ring

theorem scaled_tooth_piecewiseAffine (L : ℝ) (Z : Finset ℝ) (h0 : 0 ∈ Z) (h7 : 7 ∈ Z) :
    PiecewiseAffineOn (Icc (0:ℝ) 7) (fun t => L*tooth Z t) :=
  ⟨(continuous_const.mul (tooth_lip Z).continuous).continuousOn,toothKnots Z,
    scaled_tooth_affineOff L Z h0 h7⟩

/-- A scalar profile built by adding exactly k positive-slope finite teeth. -/
inductive ToothLayers (anchors : Finset ℝ) : ℕ → (ℝ → ℝ) → Prop
  | zero : ToothLayers anchors 0 (fun _ => 0)
  | step {k F} (prev : ToothLayers anchors k F) {L : ℝ} (pos : 0 < L) {Z : Finset ℝ}
      (keep : anchors ⊆ Z) (left : 0 ∈ Z) (right : 7 ∈ Z) :
      ToothLayers anchors (k+1) (fun x => F x+L*tooth Z x)

theorem ToothLayers.piecewiseAffine {C k F} (h : ToothLayers C k F) :
    PiecewiseAffineOn (Icc (0:ℝ) 7) F := by
  induction h with
  | zero => exact .zero _
  | step _ _ _ h0 h7 ih => exact ih.add (scaled_tooth_piecewiseAffine _ _ h0 h7)

/-- An affine scalar profile times a fixed direction is affine on each
common cell. Continuity of the offset gives the values at anchor points. -/
theorem affineOff_offset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set ℝ} {B V : ℝ → E} {F : ℝ → ℝ} {C K J : Finset ℝ}
    (hK : AffineOff D K B) (hJ : AffineOff D J F)
    (cross : ∀ x y : ℝ, x ≤ y → V x ≠ V y → ∃ c ∈ C, c ∈ Icc x y) :
    AffineOff D ((K ∪ J) ∪ C) (fun t => B t + F t • V t) := by
  intro x hx y hy hxy clear
  obtain ⟨a,b,hab⟩ := hK x hx y hy hxy fun k hk => clear k (by simp [hk])
  obtain ⟨p,q,hpq⟩ := hJ x hx y hy hxy fun k hk => clear k (by simp [hk])
  have same {s t : ℝ} (hs : s ∈ Ioo x y) (ht : t ∈ Ioo x y) (hst : s ≤ t) : V s = V t := by
    by_contra h
    obtain ⟨c,hc,hsc,hct⟩ := cross s t hst h
    exact clear c (Finset.mem_union_right _ hc) ⟨hs.1.trans_le hsc,hct.trans_lt ht.2⟩
  let u := (x+y)/2
  have hu : u ∈ Ioo x y := ⟨by dsimp [u]; linarith,by dsimp [u]; linarith⟩
  refine ⟨a + p • V u, b + q • V u, fun t ht => ?_⟩
  have he : V t = V u := (le_total t u).elim (same ht hu) (fun h => (same hu ht h).symm)
  change B t + F t • V t = _
  rw [hab t ht,hpq t ht,he]
  simp only [smul_eq_mul]
  module

theorem piecewiseAffine_offset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set ℝ} {B V : ℝ → E} {F : ℝ → ℝ} {C : Finset ℝ}
    (hB : PiecewiseAffineOn D B) (hF : PiecewiseAffineOn D F)
    (cross : ∀ x y : ℝ, x ≤ y → V x ≠ V y → ∃ c ∈ C, c ∈ Icc x y)
    (cont : ContinuousOn (fun t => B t + F t • V t) D) :
    PiecewiseAffineOn D (fun t => B t + F t • V t) := by
  classical
  obtain ⟨K,hK⟩ := hB.pieces
  obtain ⟨J,hJ⟩ := hF.pieces
  exact ⟨cont,(K ∪ J) ∪ C,affineOff_offset hK hJ cross⟩

end WellNestedWordProblem.MCFG.FiniteRank

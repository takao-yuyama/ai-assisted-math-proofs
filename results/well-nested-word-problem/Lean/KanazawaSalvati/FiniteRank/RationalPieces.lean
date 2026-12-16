import KanazawaSalvati.FiniteRank.PolygonRational
import KanazawaSalvati.FiniteRank.RationalWaves

/-! A finite rational description of the polygonal witness. Fixed rational
knots identify the cells; two rational observations in an affine cell
recover its slope and intercept by rational arithmetic. -/

namespace WellNestedWordProblem.MCFG.FiniteRank

open WellNestedWordProblem.MCFG.RankThree Set

/-- A finite rational affine description on the entire reading interval. -/
structure RationalPolygon (γ : ℝ → Plane) : Prop where
  continuousOn : ContinuousOn γ (Icc 0 7)
  pieces : ∃ K : Finset ℝ, (K : Set ℝ) ⊆ rationalParameters ∧
    ∀ x ∈ Icc (0:ℝ) 7, ∀ y ∈ Icc (0:ℝ) 7, x < y →
      (∀ k ∈ K, k ∉ Ioo x y) → ∃ m b : Plane,
        RationalPoint m ∧ RationalPoint b ∧ ∀ t ∈ Ioo x y, γ t = t • m + b

theorem RationalPolygon.piecewiseAffine {γ : ℝ → Plane} (h : RationalPolygon γ) :
    PiecewiseAffineOn (Icc 0 7) γ := by
  obtain ⟨K,_,pieces⟩ := h.pieces
  refine ⟨h.continuousOn,K,fun x hx y hy hxy clear => ?_⟩
  obtain ⟨m,b,_,_,he⟩ := pieces x hx y hy hxy clear
  exact ⟨m,b,he⟩

/-- The affine formulas hold on closed cells. At an internal knot the two
adjacent formulas give the same value by continuity. -/
theorem RationalPolygon.closed_pieces {γ : ℝ → Plane} (h : RationalPolygon γ) :
    ∃ K : Finset ℝ, (K : Set ℝ) ⊆ rationalParameters ∧
    ∀ x ∈ Icc (0:ℝ) 7, ∀ y ∈ Icc (0:ℝ) 7, x < y →
      (∀ k ∈ K, k ∉ Ioo x y) → ∃ m b : Plane,
        RationalPoint m ∧ RationalPoint b ∧ ∀ t ∈ Icc x y, γ t = t • m + b := by
  obtain ⟨K,hK,pieces⟩ := h.pieces
  refine ⟨K,hK,fun x hx y hy hxy clear => ?_⟩
  obtain ⟨m,b,hm,hb,he⟩ := pieces x hx y hy hxy clear
  refine ⟨m,b,hm,hb,fun t ht => ?_⟩
  have eq : EqOn γ (fun s => s • m+b) (Ioo x y) := fun _ => he _
  exact eq.of_subset_closure (h.continuousOn.mono (Icc_subset_Icc hx.1 hy.2))
    ((continuous_id.smul continuous_const).add continuous_const).continuousOn
    Ioo_subset_Icc_self (by rw [closure_Ioo hxy.ne]) ht

/-- Every point, including a knot or either end, lies in a closed cell
whose endpoints are rational and whose interior has no knot. -/
theorem rational_knot_cell (K : Finset ℝ) (rat : (K : Set ℝ) ⊆ rationalParameters)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 7) :
    ∃ x ∈ Icc (0:ℝ) 7, ∃ y ∈ Icc (0:ℝ) 7, x ∈ rationalParameters ∧ y ∈ rationalParameters ∧
      x < y ∧ t ∈ Icc x y ∧ ∀ k ∈ K, k ∉ Ioo x y := by
  classical
  induction K using Finset.induction_on with
  | empty =>
    exact ⟨0,by norm_num,7,by norm_num,⟨0,by norm_num⟩,⟨7,by norm_num⟩,by norm_num,ht,by simp⟩
  | @insert k K _ ih =>
    obtain ⟨x,hx,y,hy,rx,ry,hxy,inside,clear⟩ := ih (fun _ h => rat (Finset.mem_insert_of_mem h))
    have rk := rat (Finset.mem_insert_self k K)
    by_cases hk : k ∈ Ioo x y
    · have hk' : k ∈ Icc (0:ℝ) 7 := ⟨hx.1.trans hk.1.le,hk.2.le.trans hy.2⟩
      rcases le_total t k with h | h
      · refine ⟨x,hx,k,hk',rx,rk,hk.1,⟨inside.1,h⟩,fun z hz hin => ?_⟩
        exact (Finset.mem_insert.mp hz).elim (fun e => (e ▸ hin.2).false)
          (fun h => clear z h ⟨hin.1,hin.2.trans hk.2⟩)
      · refine ⟨k,hk',y,hy,rk,ry,hk.2,⟨h,inside.2⟩,fun z hz hin => ?_⟩
        exact (Finset.mem_insert.mp hz).elim (fun e => (e ▸ hin.1).false)
          (fun h => clear z h ⟨hk.1.trans hin.1,hin.2⟩)
    · exact ⟨x,hx,y,hy,rx,ry,hxy,inside,fun z hz hin =>
        (Finset.mem_insert.mp hz).elim (fun e => hk (e ▸ hin)) (fun h => clear z h hin)⟩

theorem RationalPolygon.rational_value {γ : ℝ → Plane} (h : RationalPolygon γ) (t : ℚ)
    (ht : (t:ℝ) ∈ Icc (0:ℝ) 7) : RationalPoint (γ t) := by
  obtain ⟨K,hK,pieces⟩ := h.closed_pieces
  obtain ⟨x,hx,y,hy,_,_,hxy,inside,clear⟩ := rational_knot_cell K hK ht
  obtain ⟨m,b,⟨⟨m₁,hm₁⟩,⟨m₂,hm₂⟩⟩,⟨⟨b₁,hb₁⟩,⟨b₂,hb₂⟩⟩,he⟩ := pieces x hx y hy hxy clear
  rw [he t inside]
  exact ⟨⟨t*m₁+b₁,by push_cast; simp [hm₁,hb₁]⟩,⟨t*m₂+b₂,by push_cast; simp [hm₂,hb₂]⟩⟩

private theorem rational_tooth_knots {Z : Finset ℝ} (hz : (Z : Set ℝ) ⊆ rationalParameters) :
    (toothKnots Z : Set ℝ) ⊆ rationalParameters := by
  intro t ht
  rcases Finset.mem_union.mp ht with h | h
  · exact hz h
  · obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨u,hu⟩ := hz (Finset.mem_product.mp hab).1
    obtain ⟨v,hv⟩ := hz (Finset.mem_product.mp hab).2
    change (u:ℝ) = a at hu
    change (v:ℝ) = b at hv
    exact ⟨(u+v)/2,by push_cast; rw [hu,hv]⟩

theorem RationalToothLayers.rational_knots {C k F} (h : RationalToothLayers C k F) :
    ∃ K : Finset ℝ, (K : Set ℝ) ⊆ rationalParameters ∧ AffineOff (Icc (0:ℝ) 7) K F := by
  induction h with
  | zero => exact ⟨∅,by simp,fun _ _ _ _ _ _ => ⟨0,0,by simp⟩⟩
  | @step k F prev L hL Z hz keep h0 h7 ih =>
    obtain ⟨K,hK,aff⟩ := ih
    exact ⟨K ∪ toothKnots Z, fun _ h => (Finset.mem_union.mp h).elim (fun h => hK h) (fun h => rational_tooth_knots hz h),
      aff.add (scaled_tooth_affineOff L Z h0 h7)⟩

theorem RationalToothLayers.rational_value {C k F} (h : RationalToothLayers C k F) (t : ℚ) :
    F t ∈ rationalParameters := by
  induction h with
  | zero => exact ⟨0,by simp⟩
  | @step k F prev L hL Z hz keep h0 h7 ih =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨z,hmem,nearest⟩ := Z.finite_toSet.isCompact.exists_infDist_eq_dist ⟨0,h0⟩ (t:ℝ)
    obtain ⟨u,hu⟩ := hz hmem
    refine ⟨a+L*|t-u|,?_⟩
    change _ = F t + L*Metric.infDist (t:ℝ) (Z : Set ℝ)
    change (u:ℝ) = z at hu
    change (a:ℝ) = F t at ha
    rw [nearest,Real.dist_eq,←hu,←ha]
    push_cast
    rfl

/-- A scalar affine function taking rational values at two distinct rational
times has rational coefficients. -/
private theorem rational_coeff {u v : ℚ} (huv : (u:ℝ) < v) {m b : ℝ}
    (hu : (u:ℝ)*m+b ∈ rationalParameters) (hv : (v:ℝ)*m+b ∈ rationalParameters) :
    m ∈ rationalParameters ∧ b ∈ rationalParameters := by
  obtain ⟨p,hp⟩ := hu
  obtain ⟨q,hq⟩ := hv
  change (p:ℝ) = (u:ℝ)*m+b at hp
  change (q:ℝ) = (v:ℝ)*m+b at hq
  let c := (q-p)/(v-u)
  have slope : (c:ℝ)=m := by
    dsimp [c]; push_cast
    apply (div_eq_iff (sub_ne_zero.mpr huv.ne')).mpr
    linarith only [hp,hq]
  refine ⟨⟨c,slope⟩,⟨p-u*c,?_⟩⟩
  push_cast; rw [slope,hp]; ring

theorem rationalPolygon_of_affineOff {γ : ℝ → Plane} {K : Finset ℝ}
    (hc : ContinuousOn γ (Icc 0 7)) (hk : (K : Set ℝ) ⊆ rationalParameters)
    (h : AffineOff (Icc (0:ℝ) 7) K γ) (values : ∀ t : ℚ, RationalPoint (γ t)) :
    RationalPolygon γ := by
  refine ⟨hc,K,hk,fun x hx y hy hxy clear => ?_⟩
  obtain ⟨m,b,he⟩ := h _ hx _ hy hxy clear
  obtain ⟨u,hxu,huy⟩ := exists_rat_btwn hxy
  obtain ⟨v,huv,hvy⟩ := exists_rat_btwn huy
  have hU := values u
  have hV := values v
  rw [he _ ⟨hxu,huy⟩] at hU
  rw [he _ ⟨hxu.trans huv,hvy⟩] at hV
  have h₁ := rational_coeff (m := m.1) (b := b.1) huv hU.1 hV.1
  have h₂ := rational_coeff (m := m.2) (b := b.2) huv hU.2 hV.2
  exact ⟨m,b,⟨h₁.1,h₂.1⟩,⟨h₁.2,h₂.2⟩,he⟩

theorem Polygon.rational_offset_value {C k F} (layers : RationalToothLayers C k F)
    {V : ℝ → Plane} (dirs : ∀ x, RationalPoint (V x)) (t : ℚ) :
    RationalPoint (Polygon.square t+F t • V t) := by
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := Polygon.square_rational t
  obtain ⟨p,hp⟩ := layers.rational_value t
  obtain ⟨⟨v,hv⟩,⟨w,hw⟩⟩ := dirs (t:ℝ)
  refine ⟨⟨x+p*v,?_⟩,⟨y+p*w,?_⟩⟩ <;> push_cast <;> simp [hx,hy,hp,hv,hw]

theorem Polygon.rationalPolygon_offset {C k F} (layers : RationalToothLayers C k F)
    (cuts : (C : Set ℝ) ⊆ rationalParameters) {V : ℝ → Plane} (dirs : ∀ x, RationalPoint (V x))
    (jump : ∀ x y : ℝ, x ≤ y → V x ≠ V y → ∃ c ∈ C, c ∈ Icc x y)
    (hc : ContinuousOn (fun x => Polygon.square x+F x • V x) (Icc 0 7)) :
    RationalPolygon (fun x => Polygon.square x+F x • V x) := by
  classical
  obtain ⟨J,hJ,aff⟩ := layers.rational_knots
  have corners : (({7/4,7/2,21/4} : Finset ℝ) : Set ℝ) ⊆ rationalParameters := by
    intro t ht
    simp only [Finset.coe_insert,Finset.coe_singleton,Set.mem_insert_iff,Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨7/4,by norm_num⟩
    · exact ⟨7/2,by norm_num⟩
    · exact ⟨21/4,by norm_num⟩
  apply rationalPolygon_of_affineOff hc _ (affineOff_offset Polygon.square_affineOff aff jump)
  · exact Polygon.rational_offset_value layers dirs
  · intro t ht
    rcases Finset.mem_union.mp ht with hj | hC
    · exact (Finset.mem_union.mp hj).elim (fun h => corners h) (fun h => hJ h)
    · exact cuts hC

end WellNestedWordProblem.MCFG.FiniteRank

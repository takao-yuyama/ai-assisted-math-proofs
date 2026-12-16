import KanazawaSalvati.RankThree.Oscillation

/-!
Finite sets of zeros give triangular waves with absolute slope one.
Refining the mesh on a right-hand tail leaves earlier sample partitions
intact. This gives arbitrarily many simultaneous frequency comparisons
without fixing numerical powers for the frequencies.
-/

namespace WellNestedWordProblem.MCFG.FiniteRank

open Set Metric

noncomputable def tooth (Z : Finset ℝ) (x : ℝ) := infDist x (Z : Set ℝ)

theorem tooth_lip (Z : Finset ℝ) : LipschitzWith 1 (tooth Z) :=
  lipschitz_infDist_pt _

theorem tooth_zero {Z : Finset ℝ} {x : ℝ} (hx : x ∈ Z) : tooth Z x = 0 :=
  infDist_zero_of_mem hx

/-- A partition into full-slope edges, each incident to a zero of the wave. -/
inductive Samples (f : ℝ → ℝ) : ℝ → ℝ → ℕ → Prop
  | edge {a b} (hab : a ≤ b) (hz : f a = 0 ∨ f b = 0)
      (hv : |f b - f a| = b-a) : Samples f a b 1
  | join {a b c m n} (hab : a ≤ b) (hbc : b ≤ c)
      (left : Samples f a b m) (right : Samples f b c n) : Samples f a c (m+n)

theorem Samples.congrOn {f g : ℝ → ℝ} {a b n} (s : Samples f a b n)
    (h : EqOn f g (Icc a b)) : Samples g a b n := by
  induction s with
  | edge hab hz hv =>
    rw [h (left_mem_Icc.mpr hab),h (right_mem_Icc.mpr hab)] at hz hv
    exact .edge hab hz hv
  | join hab hbc _ _ ih jh =>
    exact .join hab hbc (ih (h.mono (Icc_subset_Icc le_rfl hbc)))
      (jh (h.mono (Icc_subset_Icc hab le_rfl)))

theorem tooth_samples (Z : Finset ℝ) {a b : ℝ} (ha : a ∈ Z) (hb : b ∈ Z) (hab : a < b) :
    ∃ n, Samples (tooth Z) a b n := by
  classical
  by_cases hs : ∃ c ∈ Z, a < c ∧ c < b
  · obtain ⟨c,hc,hl,hu⟩ := hs
    obtain ⟨m,hm⟩ := tooth_samples Z ha hc hl
    obtain ⟨n,hn⟩ := tooth_samples Z hc hb hu
    exact ⟨m+n,.join hl.le hu.le hm hn⟩
  · let t := (a+b)/2
    have ht : tooth Z t = (b-a)/2 := by
      apply le_antisymm
      · have h := infDist_le_dist_of_mem (s := (Z : Set ℝ)) (x := t) ha
        rw [Real.dist_eq,abs_of_nonneg (by dsimp [t]; linarith : 0 ≤ t-a)] at h
        dsimp [tooth,t] at *
        linarith
      · apply (le_infDist (show (Z : Set ℝ).Nonempty from ⟨a,ha⟩)).mpr
        intro z hz
        have h : z ≤ a ∨ b ≤ z := by
          by_contra! h
          exact hs ⟨z,hz,h⟩
        rw [Real.dist_eq]
        rcases h with hl | hr
        · exact (by dsimp [t]; linarith : (b-a)/2 ≤ t-z).trans (le_abs_self _)
        · exact (by dsimp [t]; linarith : (b-a)/2 ≤ -(t-z)).trans (neg_le_abs _)
    have hpos : 0 ≤ (b-a)/2 := by linarith
    refine ⟨2,.join (b := t) (m := 1) (n := 1) (by dsimp [t]; linarith)
      (by dsimp [t]; linarith) (.edge (by dsimp [t]; linarith) (.inl (tooth_zero ha)) ?_)
      (.edge (by dsimp [t]; linarith) (.inr (tooth_zero hb)) ?_)⟩
    · rw [ht,tooth_zero ha,sub_zero,abs_of_nonneg hpos]
      dsimp [t]; ring
    · rw [ht,tooth_zero hb,zero_sub,abs_neg,abs_of_nonneg hpos]
      dsimp [t]; ring
termination_by (Z.filter (fun x => a < x ∧ x < b)).card
decreasing_by
  all_goals
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    constructor
    · intro x hx
      obtain ⟨hz,hx⟩ := Finset.mem_filter.mp hx
      apply Finset.mem_filter.mpr
      first | exact ⟨hz,hx.1,hx.2.trans hu⟩ | exact ⟨hz,hl.trans hx.1,hx.2⟩
    · intro he
      have hmem : c ∈ Z.filter (fun x => a < x ∧ x < b) := Finset.mem_filter.mpr ⟨hc,hl,hu⟩
      rw [← he] at hmem
      simp at hmem

structure Request where
  lo : ℝ
  hi : ℝ
  right : ℝ
  tol : ℝ
  from_zero : 0 ≤ lo
  width : lo < hi
  to_end : hi ≤ 7
  gap : hi < right
  positive : 0 < tol

/-- Rational endpoints suffice for every sampled interval. The tail cutoff
and the tolerance need not be rational. -/
def Request.RationalEndpoints (J : Request) : Prop :=
  (∃ a : ℚ, (a:ℝ) = J.lo) ∧ (∃ b : ℚ, (b:ℝ) = J.hi)

noncomputable instance instDecidableEqRequest : DecidableEq Request := Classical.decEq _

def Passes (f : ℝ → ℝ) (J : Request) : Prop :=
  ∃ n, Samples f J.lo J.hi n ∧ ∀ x ∈ Icc J.right 7, (n : ℝ) * f x ≤ J.tol

/-- Finite nets for a compact interval whose points lie on or to the right
of its left endpoint. This one-sided condition protects earlier samples. -/
def HasRightNets (allowed : Set ℝ) : Prop :=
  ∀ a b e : ℝ, 0 < e → ∃ Z : Finset ℝ, (Z : Set ℝ) ⊆ allowed ∧
    (∀ z ∈ Z, a ≤ z) ∧ ∀ x ∈ Icc a b, ∃ z ∈ Z, dist x z < e

private theorem mesh_cover (a b e : ℝ) (he : 0 < e) :
    ∃ Z : Finset ℝ, (∀ z ∈ Z, a ≤ z) ∧ ∀ x ∈ Icc a b, ∃ z ∈ Z, dist x z < e := by
  classical
  obtain ⟨s,hs,hfin,hc⟩ := isCompact_Icc.finite_cover_balls (s := Icc a b) he
  refine ⟨hfin.toFinset,fun z hz => (hs (hfin.mem_toFinset.mp hz)).1,?_⟩
  intro x hx
  obtain ⟨z,hz,hx⟩ := mem_iUnion₂.mp (hc hx)
  exact ⟨z,hfin.mem_toFinset.mpr hz,hx⟩

private theorem add_tail {allowed : Set ℝ} (nets : HasRightNets allowed) {Z : Finset ℝ}
    (hallowed : (Z : Set ℝ) ⊆ allowed) {e v u : ℝ} (hZ : Z.Nonempty)
    (hsmall : ∀ x ∈ Icc 0 7, tooth Z x ≤ v-u) (he : 0 < e) :
    ∃ Y : Finset ℝ, (Y : Set ℝ) ⊆ allowed ∧ Z ⊆ Y ∧ (∀ x ∈ Icc 0 7, x ≤ u → tooth Y x = tooth Z x) ∧
      (∀ x ∈ Icc v 7, tooth Y x ≤ e) := by
  classical
  obtain ⟨C,allowedC,hC,hcover⟩ := nets v 7 e he
  refine ⟨Z ∪ C, ?_, Finset.subset_union_left, ?_, ?_⟩
  · simpa only [Finset.coe_union] using Set.union_subset hallowed allowedC
  · intro x hx hxu
    refine le_antisymm (infDist_le_infDist_of_subset (by simp) hZ) ?_
    apply (le_infDist (show ((Z ∪ C : Finset ℝ) : Set ℝ).Nonempty from
      hZ.mono Finset.subset_union_left)).mpr
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · exact infDist_le_dist_of_mem hz
    · have hvz := hC z hz
      exact (hsmall x hx).trans ((by linarith : v-u ≤ -(x-z)).trans (by rw [Real.dist_eq]; exact neg_le_abs _))
  · intro x hx
    obtain ⟨z,hz,hxz⟩ := hcover x hx
    exact (infDist_le_dist_of_mem (show z ∈ ((Z ∪ C : Finset ℝ) : Set ℝ) from
      Finset.mem_union_right _ hz)).trans hxz.le

/-- Simultaneously small amplitude everywhere and negligible amplitude to
the right of each prescribed sample interval, after paying for its samples. -/
theorem exists_wave_with_zeros_from_net {allowed : Set ℝ} (nets : HasRightNets allowed)
    (allow0 : 0 ∈ allowed) (allow7 : 7 ∈ allowed) (anchors : Finset ℝ) (S : Finset Request)
    (allowC : (anchors : Set ℝ) ⊆ allowed)
    (allowJ : ∀ J ∈ S, J.lo ∈ allowed ∧ J.hi ∈ allowed) (ε : ℝ) (hε : 0 < ε) :
    ∃ Z : Finset ℝ, (Z : Set ℝ) ⊆ allowed ∧ anchors ⊆ Z ∧ 0 ∈ Z ∧ 7 ∈ Z ∧
      (∀ x ∈ Icc 0 7, tooth Z x ≤ ε) ∧ ∀ J ∈ S, Passes (tooth Z) J := by
  classical
  let gaps := insert ε (S.image fun J => J.right-J.hi)
  have hg : gaps.Nonempty := ⟨_,Finset.mem_insert_self _ _⟩
  let e := gaps.min' hg
  have he : 0 < e := by
    change 0 < gaps.min' hg
    rcases Finset.mem_insert.mp (gaps.min'_mem hg) with h | h
    · exact h.symm ▸ hε
    · obtain ⟨J,_,hj⟩ := Finset.mem_image.mp h
      exact hj ▸ sub_pos.mpr J.gap
  have heε : e ≤ ε := gaps.min'_le _ (Finset.mem_insert_self _ _)
  have hegap {J} (hJ : J ∈ S) : e ≤ J.right-J.hi :=
    gaps.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hJ))
  obtain ⟨C,allowNet,_,hC⟩ := nets 0 7 e he
  let Z₀ := insert 0 (insert 7 (anchors ∪ C ∪ S.image Request.lo ∪ S.image Request.hi))
  have allowInitial : (Z₀ : Set ℝ) ⊆ allowed := by
    intro z hz
    simp only [Z₀,Finset.coe_insert,Finset.coe_union,Finset.coe_image,Set.mem_insert_iff,
      Set.mem_union,Set.mem_image] at hz
    rcases hz with rfl | rfl | (((h | h) | ⟨J,hJ,rfl⟩) | ⟨J,hJ,rfl⟩)
    · exact allow0
    · exact allow7
    · exact allowC h
    · exact allowNet h
    · exact (allowJ J hJ).1
    · exact (allowJ J hJ).2
  have h0 : 0 ∈ Z₀ := Finset.mem_insert_self _ _
  have h7 : 7 ∈ Z₀ := by simp [Z₀]
  have hv {Z : Finset ℝ} (hz : Z₀ ⊆ Z) (x : ℝ) (hx : x ∈ Icc 0 7) : tooth Z x ≤ e := by
    obtain ⟨z,hzC,h⟩ := hC x hx
    exact (infDist_le_dist_of_mem (s := (Z : Set ℝ)) (hz (by simp [Z₀,hzC]))).trans h.le
  let rec build (s : Finset Request) (hs : s ⊆ S) :
      ∃ Z : Finset ℝ, (Z : Set ℝ) ⊆ allowed ∧ Z₀ ⊆ Z ∧ ∀ J ∈ s, Passes (tooth Z) J := by
    by_cases hne : s.Nonempty
    · obtain ⟨J,hJ,hmax⟩ := s.exists_max_image Request.hi hne
      obtain ⟨Z,allowZ,hZ,hpasses⟩ := build (s.erase J) ((Finset.erase_subset _ _).trans hs)
      have hjs := hs hJ
      have hlo : J.lo ∈ Z := hZ (by simp [Z₀,Finset.mem_image_of_mem Request.lo hjs])
      have hhi : J.hi ∈ Z := hZ (by simp [Z₀,Finset.mem_image_of_mem Request.hi hjs])
      obtain ⟨n,hsamp⟩ := tooth_samples Z hlo hhi J.width
      obtain ⟨Y,allowY,hY,heq,htail⟩ := add_tail nets allowZ (v := J.right) (u := J.hi) ⟨_,hZ h0⟩
        (fun x hx => (hv hZ x hx).trans (hegap hjs)) (div_pos J.positive (by positivity : 0 < (n:ℝ)+1))
      have keep {K : Request} (hK : K ∈ s) : EqOn (tooth Z) (tooth Y) (Icc K.lo K.hi) :=
        fun x hx => (heq x ⟨K.from_zero.trans hx.1,hx.2.trans K.to_end⟩ (hx.2.trans (hmax K hK))).symm
      refine ⟨Y,allowY,hZ.trans hY,fun K hK => ?_⟩
      by_cases h : K = J
      · subst K
        refine ⟨n,hsamp.congrOn (keep hJ),fun x hx => ?_⟩
        have h := (le_div_iff₀ (by positivity : 0 < (n:ℝ)+1)).mp (htail x hx)
        linarith [show 0 ≤ tooth Y x from infDist_nonneg]
      · obtain ⟨m,hm,ht⟩ := hpasses K (Finset.mem_erase.mpr ⟨h,hK⟩)
        exact ⟨m,hm.congrOn (keep hK),fun x hx => (mul_le_mul_of_nonneg_left
          (infDist_le_infDist_of_subset (show (Z : Set ℝ) ⊆ Y from hY) ⟨_,hZ h0⟩)
          (Nat.cast_nonneg m)).trans (ht x hx)⟩
    · exact ⟨Z₀,allowInitial,Finset.Subset.rfl,fun J hJ => (hne ⟨J,hJ⟩).elim⟩
  termination_by s.card
  decreasing_by exact Finset.card_erase_lt_of_mem hJ
  obtain ⟨Z,allowZ,hZ,h⟩ := build S Finset.Subset.rfl
  exact ⟨Z,allowZ,(fun _ hj => hZ (by simp [Z₀,hj])),hZ h0,hZ h7,fun x hx => (hv hZ x hx).trans heε,h⟩

theorem exists_wave_with_zeros (anchors : Finset ℝ) (S : Finset Request) (ε : ℝ) (hε : 0 < ε) :
    ∃ Z : Finset ℝ, anchors ⊆ Z ∧ 0 ∈ Z ∧ 7 ∈ Z ∧ (∀ x ∈ Icc 0 7, tooth Z x ≤ ε) ∧
      ∀ J ∈ S, Passes (tooth Z) J := by
  have nets : HasRightNets univ := by
    intro a b e he
    obtain ⟨C,hC⟩ := mesh_cover a b e he
    exact ⟨C,Set.subset_univ _,hC⟩
  obtain ⟨Z,_,hz⟩ := exists_wave_with_zeros_from_net nets trivial trivial anchors S
    (Set.subset_univ _) (fun _ _ => ⟨trivial,trivial⟩) ε hε
  exact ⟨Z,hz⟩

theorem exists_wave (S : Finset Request) (ε : ℝ) (hε : 0 < ε) :
    ∃ Z : Finset ℝ, 0 ∈ Z ∧ 7 ∈ Z ∧ (∀ x ∈ Icc 0 7, tooth Z x ≤ ε) ∧
      ∀ J ∈ S, Passes (tooth Z) J := by
  obtain ⟨Z,_,hz⟩ := exists_wave_with_zeros ∅ S ε hε
  exact ⟨Z,hz⟩

end WellNestedWordProblem.MCFG.FiniteRank

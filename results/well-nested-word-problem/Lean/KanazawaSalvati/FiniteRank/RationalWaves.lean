import KanazawaSalvati.FiniteRank.Waves

/-! Finite spatial tests with rational sample endpoints have a tooth witness
with only rational breakpoints. The right tail threshold and the tolerances can
be arbitrary real numbers. -/
namespace WellNestedWordProblem.MCFG.FiniteRank

open Set Metric

/-- Parameter values which are rational. -/
def rationalParameters : Set ℝ := Set.range (fun q : ℚ => (q : ℝ))

theorem rational_right_nets : HasRightNets rationalParameters := by
  classical
  intro a b e he
  let I := {q : ℚ // a ≤ (q:ℝ)}
  let center (i : I) : ℝ := i.val
  have cover : Icc a b ⊆ ⋃ i : I, ball (center i) e := by
    intro x hx
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_add_of_pos_right x he)
    refine mem_iUnion.mpr ⟨⟨q,hx.1.trans hq.le⟩,?_⟩
    change dist x (q:ℝ) < e
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hq.le)]
    linarith
  obtain ⟨s,hs⟩ := isCompact_Icc.elim_finite_subcover (fun i => ball (center i) e)
    (fun _ => isOpen_ball) cover
  refine ⟨s.image center,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨i.val,rfl⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact i.prop
  · intro x hx
    obtain ⟨i,hi,near⟩ := mem_iUnion₂.mp (hs hx)
    exact ⟨center i,Finset.mem_image_of_mem _ hi,near⟩

/-- Only the originally prescribed anchors may be irrational. -/
def AddsOnlyRationals (anchors Z : Finset ℝ) : Prop :=
  ∀ z ∈ Z, z ∈ anchors ∨ z ∈ rationalParameters

theorem exists_wave_adding_only_rationals (anchors : Finset ℝ) (S : Finset Request)
    (hs : ∀ J ∈ S, J.RationalEndpoints) (ε : ℝ) (hε : 0 < ε) :
    ∃ Z : Finset ℝ, AddsOnlyRationals anchors Z ∧ anchors ⊆ Z ∧ 0 ∈ Z ∧ 7 ∈ Z ∧
      (∀ x ∈ Icc 0 7, tooth Z x ≤ ε) ∧ ∀ J ∈ S, Passes (tooth Z) J := by
  let allowed := (anchors : Set ℝ) ∪ rationalParameters
  have nets : HasRightNets allowed := by
    intro a b e he
    obtain ⟨C,hC,h⟩ := rational_right_nets a b e he
    exact ⟨C,hC.trans Set.subset_union_right,h⟩
  obtain ⟨Z,allowedZ,rest⟩ := exists_wave_with_zeros_from_net nets
    (Or.inr ⟨0,by simp⟩) (Or.inr ⟨7,by norm_num⟩) anchors S Set.subset_union_left
    (fun J hJ => ⟨Or.inr (hs J hJ).1,Or.inr (hs J hJ).2⟩) ε hε
  exact ⟨Z,fun _ hz => allowedZ hz,rest⟩

/-- Profiles with an explicit rational mesh in each layer and a positive
integer slope. Their vertices and function values are rational at rational knots. -/
inductive RationalToothLayers (anchors : Finset ℝ) : ℕ → (ℝ → ℝ) → Prop
  | zero : RationalToothLayers anchors 0 (fun _ => 0)
  | step {k F} (prev : RationalToothLayers anchors k F) {L : ℕ} (hL : 0 < L) {Z : Finset ℝ}
      (hZ : (Z : Set ℝ) ⊆ rationalParameters) (keep : anchors ⊆ Z) (left : 0 ∈ Z) (right : 7 ∈ Z) :
      RationalToothLayers anchors (k+1) (fun x => F x+(L:ℝ)*tooth Z x)

/-- Simultaneous tests and prescribed zeros, with every chosen zero rational. -/
theorem exists_rational_wave_with_zeros (anchors : Finset ℝ) (S : Finset Request)
    (ha : (anchors : Set ℝ) ⊆ rationalParameters)
    (hs : ∀ J ∈ S, J.RationalEndpoints)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ Z : Finset ℝ, (Z : Set ℝ) ⊆ rationalParameters ∧ anchors ⊆ Z ∧ 0 ∈ Z ∧ 7 ∈ Z ∧
      (∀ x ∈ Icc 0 7, tooth Z x ≤ ε) ∧ ∀ J ∈ S, Passes (tooth Z) J := by
  obtain ⟨Z,add,rest⟩ := exists_wave_adding_only_rationals anchors S hs ε hε
  exact ⟨Z,fun {_} hz => (add _ hz).elim (fun h => ha h) id,rest⟩

end WellNestedWordProblem.MCFG.FiniteRank

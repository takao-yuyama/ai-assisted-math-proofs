import KanazawaSalvati.FiniteRank.LocalTest
import KanazawaSalvati.FiniteRank.Transfer

/-!
A saturated chain has a moving endpoint whose travel cannot be charged to
the base curve and the endpoints to its left. One spatial test detects this
strict deficit throughout a neighborhood of the chain. Compactness selects
finitely many neighborhoods, and one finite mesh passes all their tests.
-/

namespace WellNestedWordProblem.MCFG.FiniteRank

open WellNestedWordProblem.MCFG.RankThree Set Filter BigOperators
open scoped Topology

/-- At a saturated chain, one spatial test excludes every nearby perturbed chain.
Only the initial and final layouts of a short time window enter the neighborhood. -/
theorem WaveFamily.saturation_test {q : ℕ} {T L bnd : ℝ} {B : PlanePath} {S : Slices q T}
    {anchors : Finset ℝ} {R : Finset ℝ → PlanePath} (wave : WaveFamily L anchors R)
    (hL : 0 < L) (hB : 0 ≤ bnd) (hbig : 2*8^(Fintype.card (End q))*bnd < L)
    (hb : ∀ x ∈ Icc (0:ℝ) 7, ∀ y ∈ Icc 0 7, ‖B x-B y‖ ≤ bnd*|x-y|)
    (hS : IsChain B S) (s : Icc (0:ℝ) T) (hs : s.val < T) (hw : Wide (S s) 0) :
    ∃ J : Request, ∀ᶠ P in 𝓝 S, ∀ Z : Finset ℝ, anchors ⊆ Z →
      (∀ x ∈ Icc (0:ℝ) 7, tooth Z x ≤ 1) → Passes (tooth Z) J →
      ¬ IsChain (fun x => B x+R Z x) P := by
  classical
  obtain ⟨d,hd,hwide⟩ := exists_wide_pos hw
  let D := min (d/32) ((T-s.val)/2)
  have hD : 0 < D := lt_min (by positivity) (by linarith)
  have hdD : 32*D ≤ d := by linarith [min_le_left (d/32) ((T-s.val)/2)]
  let t : Icc (0:ℝ) T := ⟨s.val+D,by linarith [s.prop.1],by
    have := min_le_right (d/32) ((T-s.val)/2); dsimp [D]; linarith⟩
  have hst : s ≤ t := by change s.val ≤ s.val+D; linarith
  have htD : t.val-s.val = D := by dsimp [t]; ring
  obtain ⟨J,U,hU,exclude⟩ := wave.local_test hL hB hbig hb (show s.val < t.val by dsimp [t]; linarith)
    (S s) (S t) (wide_mono hwide (by linarith)) (hS.nested hst)
    (by rw [hS.mass_eq,hS.mass_eq]; ring)
  refine ⟨J, ?_⟩
  have hpair := ((continuous_apply s).prodMk (continuous_apply t)).tendsto S
  have wide : ∀ᶠ P in 𝓝 S, Wide (P s) (3*(t.val-s.val)) :=
    ((continuous_apply s).tendsto S) ((isOpen_wide q _).mem_nhds (wide_mono hwide (by linarith)))
  filter_upwards [hpair hU,wide] with P hnear hw'
  intro Z hanchors hZ hp hP
  obtain ⟨e,he,test⟩ := exclude Z hanchors hZ hp
  obtain ⟨W,hW⟩ := window_of_wide hP s t hst hw'
  apply test _ _ hnear W (hW _) (hW _)
  intro u
  simpa [W.balance u] using he.le

theorem saturation_test {q : ℕ} {T L bnd : ℝ} {B : PlanePath} {S : Slices q T}
    (hL : 0 < L) (hB : 0 ≤ bnd) (hbig : 2*8^(Fintype.card (End q))*bnd < L)
    (hb : ∀ x ∈ Icc (0:ℝ) 7, ∀ y ∈ Icc 0 7, ‖B x-B y‖ ≤ bnd*|x-y|)
    (hS : IsChain B S) (s : Icc (0:ℝ) T) (hs : s.val < T) (hw : Wide (S s) 0) :
    ∃ J : Request, ∀ᶠ P in 𝓝 S, ∀ Z : Finset ℝ,
      (∀ x ∈ Icc (0:ℝ) 7, tooth Z x ≤ 1) → Passes (tooth Z) J →
      ¬ IsChain (fun x => B x+waveVector L Z x) P := by
  obtain ⟨J,hJ⟩ := (circle_waveFamily hL.le).saturation_test hL hB hbig hb hS s hs hw
  exact ⟨J,hJ.mono fun _ h Z => h Z (Finset.empty_subset _)⟩

/-- Every saturated time before the last time is impossible in the limit. -/
theorem not_wide_limit {α : Type*} {l : Filter α} [l.NeBot] {q : ℕ} {T L bnd : ℝ}
    {B : PlanePath} {Z : α → Finset ℝ} {P : α → Slices q T} {S : Slices q T}
    (hL : 0 < L) (hB : 0 ≤ bnd) (hbig : 2*8^(Fintype.card (End q))*bnd < L)
    (hb : ∀ x ∈ Icc (0:ℝ) 7, ∀ y ∈ Icc 0 7, ‖B x-B y‖ ≤ bnd*|x-y|)
    (hamp : ∀ n x, x ∈ Icc (0:ℝ) 7 → tooth (Z n) x ≤ 1)
    (hpasses : ∀ J, ∀ᶠ n in l, Passes (tooth (Z n)) J)
    (hP : ∀ n, IsChain (fun x => B x+waveVector L (Z n) x) (P n))
    (hlim : Tendsto P l (𝓝 S)) (hS : IsChain B S) (s : Icc (0:ℝ) T) (hs : s.val < T) :
    ¬ Wide (S s) 0 := by
  intro hw
  obtain ⟨J,hJ⟩ := saturation_test hL hB hbig hb hS s hs hw
  obtain ⟨n,hn,hpass⟩ := ((hlim.eventually hJ).and (hpasses J)).exists
  exact hn (Z n) (hamp n) hpass (hP n)

/-- A wave of height at most δ changes the displacement of q intervals
by at most 2qLδ, as each of the 2q endpoints moves by at most Lδ in the plane. -/
private theorem WaveFamily.background_error {q : ℕ} {T L δ : ℝ} {B : PlanePath} {Z : Finset ℝ}
    {anchors : Finset ℝ} {R : Finset ℝ → PlanePath} (wave : WaveFamily L anchors R)
    (hC : anchors ⊆ Z) {P : Slices q T} (hL : 0 ≤ L) (hδ : ∀ x ∈ Icc (0:ℝ) 7, tooth Z x ≤ δ)
    (hP : IsChain (fun x => B x+R Z x) P) (t : Icc (0:ℝ) T) :
    ‖displacement B (P t).spans‖ ≤ 2*q*L*δ := by
  have h (x : ℝ) (hx : x ∈ Icc 0 7) : ‖B x-(B x+R Z x)‖ ≤ L*δ := by
    simpa using (wave.bound hC x hx).trans (mul_le_mul_of_nonneg_left (hδ x hx) hL)
  have he := disp_close (f := B) (g := fun x => B x+R Z x) (I := (P t).spans)
    (fun i => h _ (coord_mem (P t) (i,false))) (fun i => h _ (coord_mem (P t) (i,true)))
  simpa [hP.balance t,mul_assoc] using he

/-- A positive height bound and finitely many spatial tests suffice:
every mesh meeting these constraints obstructs a chain of the next rank. -/
theorem WaveFamily.finite_layer_tests {r : ℕ} {T L bnd : ℝ} {B : PlanePath}
    {anchors : Finset ℝ} {R : Finset ℝ → PlanePath} (wave : WaveFamily L anchors R)
    (hT : 0 < T) (hL : 0 < L) (hB : 0 ≤ bnd)
    (hbig : 2*8^(Fintype.card (End (r+1)))*bnd < L) (hc : Continuous B)
    (hb : ∀ x ∈ Icc (0:ℝ) 7, ∀ y ∈ Icc 0 7, ‖B x-B y‖ ≤ bnd*|x-y|)
    (hn : ¬ HasChain r B T) :
    ∃ δ > (0:ℝ), ∃ tests : Finset Request, ∀ Z : Finset ℝ, anchors ⊆ Z →
      (∀ x ∈ Icc (0:ℝ) 7, tooth Z x ≤ δ) → (∀ J ∈ tests, Passes (tooth Z) J) →
      ¬ HasChain (r+1) (fun x => B x+R Z x) T := by
  classical
  -- Work in the compact space of nested layouts with the correct masses.
  let K := ShapeChains (r+1) T
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isClosed_shapeChains _ _).isCompact
  have local_test (S : K) : ∃ δ > (0:ℝ), ∃ tests : Finset Request,
      ∀ᶠ P in 𝓝 S, ∀ Z : Finset ℝ, anchors ⊆ Z → (∀ x ∈ Icc (0:ℝ) 7, tooth Z x ≤ δ) →
        (∀ J ∈ tests, Passes (tooth Z) J) → ¬ IsChain (fun x => B x+R Z x) P.val := by
    by_cases hbal : ∀ t, displacement B (S.val t).spans = 0
    · have hS : IsChain B S.val := ⟨S.prop.1, hbal, fun {_ _} => S.prop.2 _ _⟩
      obtain ⟨s,hs,hw⟩ : ∃ s : Icc (0:ℝ) T, s.val < T ∧ Wide (S.val s) 0 := by
        by_contra! h; exact hn (reduce_through_endpoint hT hS h)
      obtain ⟨J,hJ⟩ := wave.saturation_test hL hB hbig hb hS s hs hw
      refine ⟨1,zero_lt_one,{J}, ?_⟩
      filter_upwards [(continuous_subtype_val.tendsto S).eventually hJ] with P h
      exact fun Z hC hZ hp => h Z hC hZ (hp J (by simp))
    · -- Nonzero background displacement already excludes small ripples.
      obtain ⟨t,ht⟩ := not_forall.mp hbal
      obtain ⟨δ,hδ,hlt⟩ := exists_pos_mul_lt (norm_pos_iff.mpr ht) (2*(r+1:ℕ)*L)
      have ev : Continuous (fun P : K => P.val t) := (continuous_apply t).comp continuous_subtype_val
      have hd := ((continuous_displacement hc Layout.continuous_spans).comp ev).norm
      refine ⟨δ,hδ,∅, ?_⟩
      filter_upwards [tendsto_const_nhds.eventually_lt (hd.tendsto S) hlt] with P h
      exact fun Z hC hZ _ hP => h.not_ge (wave.background_error hC hL.le hZ hP t)
  choose δ hδ tests htest using local_test
  let V (S : K) : Set K := {P | ∀ Z : Finset ℝ, anchors ⊆ Z → (∀ x ∈ Icc (0:ℝ) 7, tooth Z x ≤ δ S) →
    (∀ J ∈ tests S, Passes (tooth Z) J) → ¬ IsChain (fun x => B x+R Z x) P.val}
  obtain ⟨family,hcover⟩ := finite_cover_nhds (U := V) htest
  -- Take all tests in the subcover and the smallest of its height bounds.
  let bounds := insert (1:ℝ) (family.image δ)
  have hne : bounds.Nonempty := ⟨_,Finset.mem_insert_self _ _⟩
  have hmin : 0 < bounds.min' hne := by
    rw [Finset.lt_min'_iff]
    exact (Finset.forall_mem_insert _ _ _).mpr ⟨zero_lt_one, Finset.forall_mem_image.mpr fun {S} _ => hδ S⟩
  refine ⟨bounds.min' hne,hmin,family.biUnion tests, ?_⟩
  rintro Z hC hZ hpass ⟨P,hP⟩
  let candidate : K := ⟨P,hP.mass_eq,fun _ _ h => hP.nested h⟩
  have hm : candidate ∈ ⋃ S ∈ family, V S := hcover.symm ▸ mem_univ candidate
  obtain ⟨S,hK,hV⟩ := mem_iUnion₂.mp hm
  exact hV Z hC (fun x hx => (hZ x hx).trans (bounds.min'_le _ (Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem δ hK)))) (fun J hJ => hpass J (Finset.mem_biUnion.mpr ⟨S,hK,hJ⟩)) hP

theorem finite_layer_tests {r : ℕ} {T L bnd : ℝ} {B : PlanePath}
    (hT : 0 < T) (hL : 0 < L) (hB : 0 ≤ bnd)
    (hbig : 2*8^(Fintype.card (End (r+1)))*bnd < L) (hc : Continuous B)
    (hb : ∀ x ∈ Icc (0:ℝ) 7, ∀ y ∈ Icc 0 7, ‖B x-B y‖ ≤ bnd*|x-y|)
    (hn : ¬ HasChain r B T) :
    ∃ δ > (0:ℝ), ∃ tests : Finset Request, ∀ Z : Finset ℝ,
      (∀ x ∈ Icc (0:ℝ) 7, tooth Z x ≤ δ) → (∀ J ∈ tests, Passes (tooth Z) J) →
      ¬ HasChain (r+1) (fun x => B x+waveVector L Z x) T := by
  obtain ⟨δ,hδ,tests,h⟩ := (circle_waveFamily hL.le).finite_layer_tests hT hL hB hbig hc hb hn
  exact ⟨δ,hδ,tests,fun Z => h Z (Finset.empty_subset _)⟩

/-- Contrapositive of rank reduction. Both the background curve and the
positive duration are fixed before choosing the mesh. The amplitude of the
new ripple can be made arbitrarily small at the prescribed slope. -/
theorem WaveFamily.add_layer {r : ℕ} {T L bnd : ℝ} {B : PlanePath}
    {anchors : Finset ℝ} {R : Finset ℝ → PlanePath} (wave : WaveFamily L anchors R)
    (hT : 0 < T) (hL : 0 < L) (hB : 0 ≤ bnd)
    (hbig : 2*8^(Fintype.card (End (r+1)))*bnd < L) (hc : Continuous B)
    (hb : ∀ x ∈ Icc (0:ℝ) 7, ∀ y ∈ Icc 0 7, ‖B x-B y‖ ≤ bnd*|x-y|)
    (hn : ¬ HasChain r B T) (ε : ℝ) (hε : 0 < ε) :
    ∃ Z : Finset ℝ, anchors ⊆ Z ∧ 0 ∈ Z ∧ 7 ∈ Z ∧ (∀ x ∈ Icc 0 7, tooth Z x ≤ ε) ∧
      ¬ HasChain (r+1) (fun x => B x+R Z x) T := by
  obtain ⟨δ,hδ,tests,hcert⟩ := wave.finite_layer_tests hT hL hB hbig hc hb hn
  obtain ⟨Z,hC,h0,h7,hamp,hpass⟩ := exists_wave_with_zeros anchors tests (min ε δ) (lt_min hε hδ)
  exact ⟨Z,hC,h0,h7,fun x hx => (hamp x hx).trans (min_le_left _ _),
    hcert Z hC (fun x hx => (hamp x hx).trans (min_le_right _ _)) hpass⟩

theorem add_layer {r : ℕ} {T L bnd : ℝ} {B : PlanePath}
    (hT : 0 < T) (hL : 0 < L) (hB : 0 ≤ bnd)
    (hbig : 2*8^(Fintype.card (End (r+1)))*bnd < L) (hc : Continuous B)
    (hb : ∀ x ∈ Icc (0:ℝ) 7, ∀ y ∈ Icc 0 7, ‖B x-B y‖ ≤ bnd*|x-y|)
    (hn : ¬ HasChain r B T) (ε : ℝ) (hε : 0 < ε) :
    ∃ Z : Finset ℝ, 0 ∈ Z ∧ 7 ∈ Z ∧ (∀ x ∈ Icc 0 7, tooth Z x ≤ ε) ∧
      ¬ HasChain (r+1) (fun x => B x+waveVector L Z x) T := by
  obtain ⟨Z,_,hz⟩ := (circle_waveFamily hL.le).add_layer hT hL hB hbig hc hb hn ε hε
  exact ⟨Z,hz⟩

end WellNestedWordProblem.MCFG.FiniteRank

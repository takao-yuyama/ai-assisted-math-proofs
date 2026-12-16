import KanazawaSalvati.FiniteRank.LocalTest
import KanazawaSalvati.FiniteRank.RationalWaves
import KanazawaSalvati.FiniteRank.ObservationInterpolation

/-! One obstruction step on finite observation grids. Both compactness
arguments are over finitely many endpoint coordinates. The spatial mesh is
chosen before the observation mesh that resolves it. -/
namespace WellNestedWordProblem.MCFG.FiniteRank
open WellNestedWordProblem.MCFG.RankThree Set Filter
open scoped Topology

private theorem finite_budget {ι : Type*} [Finite ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ e > (0:ℝ), ∀ i, e ≤ f i := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  by_cases hn : (Finset.univ : Finset ι).Nonempty
  · obtain ⟨i,_,hmin⟩ := Finset.univ.exists_min_image f hn
    exact ⟨f i,hf i,fun j => hmin j (Finset.mem_univ j)⟩
  · exact ⟨1,zero_lt_one,fun j => (hn ⟨j,Finset.mem_univ j⟩).elim⟩

/-- Compactify only the first and last layout of a window. The open cover
at a fixed pair is chosen before selecting the mesh. After the mesh is fixed,
finitely many positive error tolerances have a common positive lower bound. -/
private theorem WaveFamily.pair_tests {q : ℕ} {L b : ℝ} {B : PlanePath}
    {anchors : Finset ℝ} {R : Finset ℝ → PlanePath} (wave : WaveFamily L anchors R)
    (hL : 0 < L) (hb : 0 ≤ b) (slope : 2*8^Fintype.card (End q)*b < L)
    (lip : ∀ x ∈ Icc (0:ℝ) 7, ∀ y ∈ Icc (0:ℝ) 7, ‖B x-B y‖ ≤ b*|x-y|)
    {s t δ : ℝ} (hst : s < t) (room : 32*(t-s) < δ) :
    ∃ tests : Finset Request, (∀ J ∈ tests, J.RationalEndpoints) ∧ ∀ Z : Finset ℝ, anchors ⊆ Z →
      (∀ x ∈ Icc (0:ℝ) 7, tooth Z x ≤ 1) → (∀ J ∈ tests, Passes (tooth Z) J) →
      ∃ e > (0:ℝ), ∀ (p z : Layout 7 q), Wide p δ → cover z.spans ⊆ cover p.spans →
        mass p.spans-mass z.spans=t-s → ∀ {H : PlanePath} (W : StableEnds H q s t),
        W.spans ⟨s,le_rfl,hst.le⟩ = p.spans → W.spans ⟨t,hst.le,le_rfl⟩ = z.spans →
        ¬ (∀ u, ‖displacement (fun x => B x+R Z x) (W.spans u)‖ ≤ e) := by
  classical
  let K : Set (Layout 7 q × Layout 7 q) := {v |
    (∀ i, δ ≤ (v.1.spans i).length) ∧ (∀ i j, i < j → (v.1.spans i).2+δ ≤ (v.1.spans j).1) ∧
    cover v.2.spans ⊆ cover v.1.spans ∧ mass v.1.spans-mass v.2.spans=t-s}
  have closed : IsClosed K := by
    simp only [K,Set.ofPred_and,Set.ofPred_forall]
    apply IsClosed.inter (isClosed_iInter fun i => isClosed_le continuous_const
      (((Layout.continuous_spans i).snd.sub (Layout.continuous_spans i).fst).comp continuous_fst))
    apply IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le (((Layout.continuous_spans i).snd.comp continuous_fst).add continuous_const)
        ((Layout.continuous_spans j).fst.comp continuous_fst))
    exact (Layout.isClosed_subset.preimage (continuous_snd.prodMk continuous_fst)).inter
      (isClosed_eq (((continuous_mass Layout.continuous_spans).comp continuous_fst).sub
        ((continuous_mass Layout.continuous_spans).comp continuous_snd)) continuous_const)
  let : CompactSpace K := isCompact_iff_compactSpace.mp closed.isCompact
  have wide (v : K) : Wide v.val.1 (32*(t-s)) :=
    ⟨fun i => room.trans_le (v.prop.1 i), fun i j hij =>
      (add_lt_add_right room _).trans_le (v.prop.2.1 i j hij)⟩
  choose J rational U hU exclude using fun v : K => wave.local_test_rational hL hb slope lip hst v.val.1 v.val.2
    (wide v) v.prop.2.2.1 v.prop.2.2.2
  let V (v : K) : Set K := Subtype.val ⁻¹' U v
  obtain ⟨covering,hcover⟩ := finite_cover_nhds (U := V)
    (fun v => (continuous_subtype_val.tendsto v).eventually (hU v))
  refine ⟨covering.image J,fun w hw => ?_,?_⟩
  · obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hw
    exact rational v
  intro Z hZ small pass
  choose e he hlocal using fun v : covering => exclude v.val Z hZ small
    (pass _ (Finset.mem_image_of_mem _ v.prop))
  obtain ⟨cap,hcap,hmin⟩ := finite_budget e he
  refine ⟨cap,hcap,?_⟩
  intro p z hw sub massDiff H W start stop residual
  let v : K := ⟨(p,z),fun i => (hw.1 i).le,fun i j hij => (hw.2 i j hij).le,sub,massDiff⟩
  obtain ⟨u,hu,hit⟩ := mem_iUnion₂.mp (show v ∈ ⋃ u ∈ covering, V u from hcover.symm ▸ mem_univ v)
  let key : covering := ⟨u,hu⟩
  exact hlocal key p z hit W start stop (fun i => (residual i).trans (hmin key))


/-- Add one layer using only finite endpoint arrays. A spatial mesh passes
the finite tests for every old observation. Its selection determines how
fine the subsequent time samples must be. -/
theorem WaveFamily.finite_add_rational_layer {r : ℕ} {T L b : ℝ} {B : PlanePath}
    {anchors : Finset ℝ} {R : Finset ℝ → PlanePath} (wave : WaveFamily L anchors R)
    (_hT : 0 < T) (hL : 0 < L) (hb : 0 ≤ b)
    (slope : 2*8^Fintype.card (End (r+1))*b < L) (hc : Continuous B)
    (lip : ∀ x ∈ Icc (0:ℝ) 7, ∀ y ∈ Icc (0:ℝ) 7, ‖B x-B y‖ ≤ b*|x-y|)
    (old : FiniteObstruction r B T) (ε : ℝ) (hε : 0 < ε) :
    ∃ Z : Finset ℝ, AddsOnlyRationals anchors Z ∧ anchors ⊆ Z ∧ 0 ∈ Z ∧ 7 ∈ Z ∧ (∀ x ∈ Icc 0 7, tooth Z x ≤ ε) ∧
      FiniteObstruction (r+1) (fun x => B x + R Z x) T := by
  classical
  obtain ⟨D,early,infeasible⟩ := old
  obtain ⟨δ,hδ,wide⟩ := observation_separation hc infeasible
  obtain ⟨d,hd,space,room⟩ := observation_window_duration hδ early
  have test (s : D) := wave.pair_tests hL hb slope lip (s := s.val.val) (t := s.val.val+d)
    (by linarith) (by simpa using space)
  choose tests rational detect using test
  let allTests := Finset.univ.biUnion tests
  obtain ⟨a,ha,small⟩ := exists_pos_mul_lt hδ (2*((r+1:ℕ):ℝ)*L)
  have allRat (J : Request) (hJ : J ∈ allTests) : J.RationalEndpoints := by
    obtain ⟨s,_,hs⟩ := Finset.mem_biUnion.mp hJ
    exact rational s J hs
  obtain ⟨Z,added,keep,h0,h7,height,pass⟩ := exists_wave_adding_only_rationals anchors allTests allRat
    (min 1 (min ε a)) (lt_min zero_lt_one (lt_min hε ha))
  have one x hx : tooth Z x ≤ 1 := (height x hx).trans (min_le_left ..)
  have low x hx : tooth Z x ≤ min ε a := (height x hx).trans (min_le_right ..)
  choose tol tol_pos rule using fun s : D => detect s Z keep one
    (fun J hJ => pass J (Finset.mem_biUnion.mpr ⟨s,Finset.mem_univ _,hJ⟩))
  obtain ⟨cap,hcap,hcap'⟩ := finite_budget tol tol_pos
  obtain ⟨Δ,hΔ,step⟩ := exists_pos_mul_lt hcap (b+3*L)
  obtain ⟨grid⟩ := refine_windows hd room hΔ
  let γ (x : ℝ) := B x+R Z x
  have hM : 0 ≤ b+3*L := by positivity
  have glip (x : ℝ) (hx : x ∈ Icc 0 7) (y : ℝ) (hy : y ∈ Icc 0 7) :
      ‖γ x-γ y‖ ≤ (b+3*L)*|x-y| := by
    dsimp [γ]; rw [add_sub_add_comm,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (lip x hx y hy) (wave.slow keep one x hx y hy))
  refine ⟨Z,added,keep,h0,h7,fun x hx => (low x hx).trans (min_le_left ..),grid.times,grid.early,?_⟩
  rintro ⟨P,obs⟩
  let start (s : D) : grid.times := ⟨s.val, grid.extend (mem_windowEnds_left hd room s)⟩
  let stop (s : D) : grid.times := ⟨rightTime hd room s, grid.extend (mem_windowEnds_right hd room s)⟩
  have massAt (t : grid.times) := sub_eq_zero.mp (abs_nonpos_iff.mp (obs.1 t))
  have balanced (t : grid.times) : displacement γ (P t).spans = 0 := norm_le_zero_iff.mp (obs.2.1 t)
  have approx : ObservesWithin B δ (fun s => P (start s)) := by
    refine ⟨fun s => (obs.1 (start s)).trans hδ.le, ?_, fun s t hst => obs.2.2 _ _ hst⟩
    intro s
    let p := P (start s)
    have bound (x : ℝ) (hx : x ∈ Icc 0 7) : ‖B x-γ x‖ ≤ L*a := by
      rw [show B x-γ x = -R Z x by dsimp [γ]; abel,norm_neg]
      exact (wave.bound keep x hx).trans (mul_le_mul_of_nonneg_left ((low x hx).trans (min_le_right ..)) hL.le)
    have h := disp_close (f := B) (g := γ) (I := p.spans)
      (fun i => bound _ (coord_mem p (i,false))) (fun i => bound _ (coord_mem p (i,true)))
    rw [show displacement γ p.spans = 0 from balanced _,sub_zero,Fintype.card_fin] at h
    exact h.trans ((by ring : 2*((r+1:ℕ):ℝ)*(L*a) = (2*((r+1:ℕ):ℝ)*L)*a) ▸ small.le)
  obtain ⟨s,hw⟩ := wide _ approx
  have narrow : 3*d ≤ δ := by linarith
  obtain ⟨W,hstart,hstop,residual⟩ := interpolated_window_of_refinement grid P obs hM glip s
    (wide_mono hw narrow)
  have nest : cover (P (stop s)).spans ⊆ cover (P (start s)).spans :=
    obs.2.2 _ _ (show s.val.val ≤ s.val.val+d by linarith)
  have loss : mass (P (start s)).spans-mass (P (stop s)).spans = s.val.val+d-s.val.val := by
    rw [massAt,massAt]; change (7-s.val.val)-(7-(s.val.val+d)) = _; ring
  exact rule s _ _ hw nest loss W hstart hstop (fun t => (residual t).trans (step.le.trans (hcap' s)))

/-- Forget the arithmetic provenance of the newly added knots. -/
theorem WaveFamily.finite_add_layer {r : ℕ} {T L b : ℝ} {B : PlanePath}
    {anchors : Finset ℝ} {R : Finset ℝ → PlanePath} (wave : WaveFamily L anchors R)
    (hT : 0 < T) (hL : 0 < L) (hb : 0 ≤ b)
    (slope : 2*8^Fintype.card (End (r+1))*b < L) (hc : Continuous B)
    (lip : ∀ x ∈ Icc (0:ℝ) 7, ∀ y ∈ Icc (0:ℝ) 7, ‖B x-B y‖ ≤ b*|x-y|)
    (old : FiniteObstruction r B T) (ε : ℝ) (hε : 0 < ε) :
    ∃ Z : Finset ℝ, anchors ⊆ Z ∧ 0 ∈ Z ∧ 7 ∈ Z ∧ (∀ x ∈ Icc 0 7, tooth Z x ≤ ε) ∧
      FiniteObstruction (r+1) (fun x => B x + R Z x) T := by
  obtain ⟨Z,_,rest⟩ := wave.finite_add_rational_layer hT hL hb slope hc lip old ε hε
  exact ⟨Z,rest⟩

end WellNestedWordProblem.MCFG.FiniteRank

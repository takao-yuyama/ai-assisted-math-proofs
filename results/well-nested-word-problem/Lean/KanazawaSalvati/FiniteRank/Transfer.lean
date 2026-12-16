import KanazawaSalvati.FiniteRank.ArcLoss
import KanazawaSalvati.FiniteRank.Chains
import KanazawaSalvati.FiniteRank.Circle
import KanazawaSalvati.RankThree.Descent
import KanazawaSalvati.RankThree.Digitization

/-! On short circular arcs a common tangent controls all pieces. On longer arcs
a positive chord survives a small total loss of time. This dichotomy bounds binary
forks uniformly before the curve and rank are chosen. -/

namespace WellNestedWordProblem.MCFG.FiniteRank

open WellNestedWordProblem.MCFG.RankThree Set BigOperators Real

theorem disp_close {ι : Type*} [Fintype ι] {f g : PlanePath} {I : ι → Span} {A : ℝ}
    (hlo : ∀ i, ‖f (I i).1-g (I i).1‖ ≤ A) (hhi : ∀ i, ‖f (I i).2-g (I i).2‖ ≤ A) :
    ‖displacement f I-displacement g I‖ ≤ 2*Fintype.card ι*A := by
  unfold displacement
  rw [← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : ι, (A+A) := Finset.sum_le_sum fun i _ => by
      rw [show f (I i).2-f (I i).1-(g (I i).2-g (I i).1) =
        (f (I i).2-g (I i).2)-(f (I i).1-g (I i).1) by abel]
      exact (norm_sub_le _ _).trans (add_le_add (hhi i) (hlo i))
    _ = _ := by simp; ring

-- Bound sin of the half angle by the concave chord on [0,π/2].
private theorem half_turn_bound {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 7) :
    2*min d (7-d)/7 ≤ sin (ω*d/2) := by
  let u := min d (7-d)
  have hu : 0 ≤ u := le_min hd (sub_nonneg.mpr hd')
  have hhalf : u ≤ 7/2 := by dsimp [u]; rcases le_total d (7-d) with h | h <;> simp [h] <;> linarith
  have hu' : ω*u/2 ≤ π/2 := by linarith [mul_le_mul_of_nonneg_left hhalf omega_pos.le,omega_period]
  have h := mul_le_sin (div_nonneg (mul_nonneg omega_pos.le hu) (by norm_num) : 0 ≤ ω*u/2) hu'
  rw [show 2/π*(ω*u/2) = 2*u/7 by unfold ω; field_simp] at h
  have he : sin (ω*u/2) = sin (ω*d/2) := by
    rcases le_total d (7-d) with hl | hl
    · simp [u,min_eq_left hl]
    · rw [show u = 7-d from min_eq_right hl,show ω*(7-d)/2 = π-ω*d/2 by linarith [omega_period] ,sin_pi_sub]
  exact h.trans_eq he

private theorem midpoint_chord {Q A F} (h : Band Q A F) {s t : ℝ}
    (hs : s ∈ Icc (0:ℝ) 7) (ht : t ∈ Icc (0:ℝ) 7) (hst : s ≤ t) :
    2*min (t-s) (7-(t-s))/7 ≤ ‖radial F t-radial F s‖ := by
  let θ := ω*(t-s)/2
  have hsin := half_turn_bound (sub_nonneg.mpr hst) (by linarith [hs.1,ht.2])
  have hm : 0 ≤ min (t-s) (7-(t-s)) := le_min (sub_nonneg.mpr hst) (by linarith [ht.2,hs.1])
  change 2*min (t-s) (7-(t-s))/7 ≤ sin θ at hsin
  have hpos : 0 ≤ sin θ := (by linarith : 0 ≤ 2*min (t-s) (7-(t-s))/7).trans hsin
  have proj := tangent_bound ((s+t)/2) (radial F t-radial F s)
  rw [map_sub,radial,radial,tangent_smul,tangent_smul,tangent_circle,tangent_circle,
    show ω*(t-(s+t)/2) = θ by dsimp [θ]; ring,
    show ω*(s-(s+t)/2) = -θ by dsimp [θ]; ring,sin_neg] at proj
  change (1+F t)*sin θ-(1+F s)* -sin θ ≤ 2*‖radial F t-radial F s‖ at proj
  nlinarith only [hsin,proj,mul_nonneg (h.nonneg s hs) hpos,mul_nonneg (h.nonneg t ht) hpos]

/-- Any nonnegative radial profile traces a simple curve over one turn. -/
theorem Band.radial_simple {Q A F a b} (h : Band Q A F) (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ 7) (hd : b-a < 7) : radial F a ≠ radial F b := by
  intro he
  have bound := midpoint_chord h ⟨ha,hab.le.trans hb⟩ ⟨ha.trans hab.le,hb⟩ hab.le
  rw [he,sub_self,norm_zero] at bound
  have positive := lt_min (sub_pos.mpr hab) (sub_pos.mpr hd)
  linarith

/-- A chord estimate in terms of circular distance applies to either choice
of the arc between its endpoints, including the arc through the seam. -/
theorem arc_chord_lower {γ : PlanePath} (closed : γ 0 = γ 7) {c : ℝ}
    (chord : ∀ {s t : ℝ}, s ∈ Icc (0:ℝ) 7 → t ∈ Icc (0:ℝ) 7 → s ≤ t →
      c * min (t-s) (7-(t-s))/7 ≤ ‖γ t-γ s‖) (a : CircularArc) :
    c * min (mass a.spans) (7-mass a.spans)/7 ≤ ‖displacement γ a.spans‖ := by
  have h := chord (a.2.val 0).1.prop (a.2.val 0).2.prop (a.2.valid_span 0)
  rw [a.mass_eq,a.disp_eq closed]
  split_ifs
  · rw [norm_sub_rev,show (a.2.spans 0).1+7-(a.2.spans 0).2 = 7-((a.2.spans 0).2-(a.2.spans 0).1) by ring,
      sub_sub_cancel,min_comm]
    exact h
  · exact h

/-- Any nonnegative radial expansion retains the circular chord bound. -/
theorem radial_arc_lower {Q A F} (h : Band Q A F) (a : CircularArc) :
    2*min (mass a.spans) (7-mass a.spans)/7 ≤ ‖displacement (radial F) a.spans‖ :=
  arc_chord_lower h.closed (midpoint_chord h) a

private theorem short_mass {r : ℕ} {Q A ρ F} (h : Band Q A F) (hQ : 0 ≤ Q)
    (h₁ : ω*ρ ≤ 1/2) (h₂ : Q*ρ ≤ 1/4) (p : Layout 7 r) (a : CircularArc) (hl : mass a.spans ≤ ρ) :
    mass (cross p.spans a.spans) ≤ (8/ω)*‖displacement (radial F) (cross p.spans a.spans)‖ := by
  have hh := short_mass_of_projection (γ := radial F) (div_pos omega_pos (by norm_num) : 0 < ω/4)
    tangent tangent_wrap tangent_bound
    (fun _ ht has hat hst => tangent_gain h hQ h₁ h₂ ht has hat hst) p a hl
  convert hh using 1
  ring

def Fork (r : ℕ) (γ : PlanePath) (T E K : ℝ) : Prop :=
  ∀ (p : Layout 7 r) (a : CircularArc), 7-mass p.spans ≤ T →
    mass (cross p.spans a.spans) ≤ mass p.spans/2 →
    ‖displacement γ (cross p.spans a.spans)‖ ≤ E →
    mass (cross p.spans a.spans) ≤ K*‖displacement γ (cross p.spans a.spans)‖

/-- A light child of a nearly full parent lies on a short arc whenever
its displacement is small. The positive chord bound on the intermediate
arc lengths and the Lipschitz constant determine the time and tolerance;
the estimate for fragments of a short arc then gives the fork bound. -/
theorem uniform_fork_of_arc_bounds {ρ e L : ℝ} (he : 0 < e) (hL : 0 ≤ L) :
    ∃ T > 0, T ≤ 1 ∧ ∃ E > 0, ∀ (γ : PlanePath),
      (∀ x y, x ∈ Icc (0:ℝ) 7 → y ∈ Icc (0:ℝ) 7 → ‖γ y-γ x‖ ≤ L*|y-x|) →
      (∀ a : CircularArc, ρ ≤ mass a.spans → mass a.spans ≤ 5 → e ≤ ‖displacement γ a.spans‖) →
      ∀ {r : ℕ} {K : ℝ}, (∀ (p : Layout 7 r) (a : CircularArc), mass a.spans ≤ ρ →
        mass (cross p.spans a.spans) ≤ K*‖displacement γ (cross p.spans a.spans)‖) →
      Fork r γ T E K := by
  obtain ⟨δ,hδ,hsmall⟩ := exists_pos_mul_lt (half_pos he) (2*L)
  refine ⟨min 1 δ,lt_min zero_lt_one hδ,min_le_left _ _,e/2,half_pos he,?_⟩
  intro γ lip chord r K short p a loss light balance
  apply short p a
  by_contra! long
  let C := cross p.spans a.spans
  have length := arc_missing_displacement (f := id) zero_le_one (fun x y _ _ => by simp [Real.norm_eq_abs]) p a
  change |mass a.spans-mass C| ≤ 2*1*(7-mass p.spans) at length
  change mass C ≤ mass p.spans/2 at light
  have len : mass a.spans ≤ 5 := by linarith [(abs_le.mp length).2,loss.trans (min_le_left _ _)]
  have omitted := arc_missing_displacement hL lip p a
  have cap := mul_le_mul_of_nonneg_left (loss.trans (min_le_right _ _)) (show 0 ≤ 2*L by positivity)
  linarith only [chord a long.le len, norm_le_norm_sub_add (displacement γ a.spans) (displacement γ C),
    omitted,cap,hsmall,balance]

/-- Once the slope cap is fixed, every admissible radial profile and every finite rank
share the same positive time and balance tolerance. -/
theorem uniform_fork_all_ranks (Q : ℝ) (hQ : 0 ≤ Q) :
    ∃ T > 0, T ≤ 1 ∧ ∃ E > 0, ∀ {A F}, Band Q A F → ∀ r, Fork r (radial F) T E (8/ω) := by
  let ρ := 1/(8*(Q+1))
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρ' : 8*(Q+1)*ρ = 1 := by dsimp [ρ]; field_simp
  have h₁ : ω*ρ ≤ 1/2 := by nlinarith [mul_le_mul_of_nonneg_right omega_le hρ.le,mul_nonneg hQ hρ.le]
  have h₂ : Q*ρ ≤ 1/4 := by nlinarith [mul_nonneg hQ hρ.le]
  let e := 2*min ρ 2/7
  have he : 0 < e := by dsimp [e]; exact div_pos (mul_pos (by norm_num) (lt_min hρ (by norm_num))) (by norm_num)
  let L := Q+2*(1+7*Q)
  have hL : 0 ≤ L := by dsimp [L]; linarith
  obtain ⟨T,hT,hT',E,hE,fork⟩ := uniform_fork_of_arc_bounds (ρ := ρ) he hL
  refine ⟨T,hT,hT',E,hE,?_⟩
  intro A F hF r
  apply fork _ _ _ (short_mass hF hQ h₁ h₂)
  -- Anchoring F at zero bounds its height by 7Q, independently of A.
  · intro x y hx hy
    apply ripple_lip (F := fun x => 1+F x) (K := Q) (A := 1+7*Q)
    · simpa using hF.lip y x
    · have hb := hF.lip x 0
      rw [hF.zero_left,sub_zero,sub_zero,abs_of_nonneg (hF.nonneg x hx),abs_of_nonneg hx.1] at hb
      rw [abs_of_nonneg (by linarith [hF.nonneg x hx])]
      linarith [mul_le_mul_of_nonneg_left hx.2 hQ]
  · intro a long len
    apply le_trans _ (radial_arc_lower hF a)
    dsimp [e]
    linarith [min_le_min long (show 2 ≤ 7-mass a.spans by linarith)]

theorem uniform_time (r : ℕ) (Q : ℝ) (hQ : 0 ≤ Q) :
    ∃ A > 0, ∃ T > 0, T ≤ 1 ∧ ∃ E > 0, ∀ F, Band Q A F → Fork r (radial F) T E (8/ω) := by
  obtain ⟨T,hT,hT₁,E,hE,hfork⟩ := uniform_fork_all_ranks Q hQ
  exact ⟨1,zero_lt_one,T,hT,hT₁,E,hE,fun _ hF => hfork hF r⟩

/-- No finite descent at accuracy ε excludes every walk with sufficiently
small spatial and temporal errors, independently of the source of this obstruction. -/
theorem excludes_fine_walks_of_path_gap {r : ℕ} {γ : PlanePath} {T E K ε : ℝ}
    (hε : 0 < ε) (hE : 0 < E) (hK : 0 ≤ K) (hfork : Fork r γ T E K)
    (gap : ¬ Nonempty (SmallStepPath r γ T ε)) :
    ∃ η > 0, ∃ τ > 0, ∀ {h : ℝ} {z : Plane} (W : TimedWalk h 0 7 z z),
      (∀ j ≤ W.word.length, ‖W.point j - γ (W.time j)‖ ≤ η) →
      (∀ j < W.word.length, W.time (j+1) - W.time j ≤ τ) → W.word ∉ concatA r := by
  -- A derivation would produce such a descent: balance error ≤ 2rη,
  -- binary loss ≤ K·2rη, and letter-insertion loss ≤ 3τ.
  obtain ⟨δ, hδ, hKδ⟩ := exists_pos_mul_lt hε K
  obtain ⟨η, hη, hbal⟩ := exists_pos_mul_lt (lt_min hE (lt_min hε hδ)) (2*(r:ℝ))
  obtain ⟨hcut, herr, hδ'⟩ := lt_min_iff.mp hbal |>.imp_right lt_min_iff.mp
  refine ⟨η, hη, ε/3, by positivity, fun W close mesh deriv => gap ?_⟩
  exact smallStepPath_of_derivation_rank W γ hε.le close mesh
    ((mul_le_mul_of_nonneg_left hδ'.le hK).trans hKδ.le) herr.le (by linarith)
    (fun p a hp hw hz => hfork p a hp hw (hz.trans hcut.le)) hK deriv

/-- Absence of a neutral chain is witnessed by an entire neighborhood of the curve:
every closed walk approximating its vertices within `η` and its time mesh within `τ`
has a word outside `concatA r`. Neither the lattice scale nor the walk is fixed in advance. -/
theorem excludes_fine_walks_of_no_chain {r : ℕ} {γ : PlanePath} {T E K : ℝ}
    (hc : Continuous γ) (hT : T ≤ 7) (hE : 0 < E) (hK : 0 ≤ K)
    (hfork : Fork r γ T E K) (hn : ¬ HasChain r γ T) :
    ∃ η > 0, ∃ τ > 0, ∀ {h : ℝ} {z : Plane} (W : TimedWalk h 0 7 z z),
      (∀ j ≤ W.word.length, ‖W.point j - γ (W.time j)‖ ≤ η) →
      (∀ j < W.word.length, W.time (j+1) - W.time j ≤ τ) → W.word ∉ concatA r := by
  -- Compactness gives a positive error at which even a discrete descent is impossible.
  obtain ⟨ε, hε, gap⟩ : ∃ ε > 0, ¬ Nonempty (SmallStepPath r γ T ε) := by
    by_contra! paths
    obtain ⟨S, hm, hb, hs⟩ := chain_of_smallStepPaths hc hT paths
    exact hn ⟨S, hm, hb, hs⟩
  exact excludes_fine_walks_of_path_gap hε hE hK hfork gap

/-- Transfer the geometric obstruction to a finite MIX word by digitizing inside
the excluded neighborhood. -/
theorem missing_of_no_chain {r : ℕ} {γ : PlanePath} {T E K : ℝ}
    (hc : Continuous γ) (hl : γ 0 = γ 7) (hT : T ≤ 7) (hE : 0 < E) (hK : 0 ≤ K)
    (hfork : Fork r γ T E K) (hn : ¬ HasChain r γ T) :
    ∃ w ∈ MIX, w ∉ concatA r := by
  obtain ⟨η, hη, τ, hτ, excluded⟩ := excludes_fine_walks_of_no_chain hc hT hE hK hfork hn
  obtain ⟨z, W, close, mesh⟩ := digitization γ hc hl hη hτ (by positivity : 0 < η/100) le_rfl
  exact ⟨W.word, W.mem_mix_of_closed (by positivity), excluded W close mesh⟩

end WellNestedWordProblem.MCFG.FiniteRank

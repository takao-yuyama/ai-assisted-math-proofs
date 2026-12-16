import KanazawaSalvati.RankThree.Layouts
import Mathlib.Analysis.SpecificLimits.Basic

/-!
Compactness for decreasing paths of supports. The product is indexed by
all target masses. It lets us take one cluster point without a choice of
a canonical endpoint presentation at degenerate supports.
-/

namespace WellNestedWordProblem.MCFG.RankThree

open Set Filter BigOperators
open scoped Topology

abbrev PlanePath := ℝ → ℝ × ℝ

structure SmallStepPath (r : ℕ) (γ : PlanePath) (δ ε : ℝ) where
  node : ℕ → Layout 7 r
  full : mass (node 0).spans = 7
  empty : ∃ n, mass (node n).spans = 0
  nested : ∀ n, cover (node (n+1)).spans ⊆ cover (node n).spans
  balance : ∀ n, ‖displacement γ (node n).spans‖ ≤ ε
  step : ∀ n, 7 - mass (node n).spans ≤ δ →
    mass (node n).spans - mass (node (n+1)).spans ≤ ε

namespace SmallStepPath

variable {r : ℕ} {γ : PlanePath} {δ ε : ℝ} (P : SmallStepPath r γ δ ε)

theorem nested_le {i j : ℕ} (h : i ≤ j) :
    cover (P.node j).spans ⊆ cover (P.node i).spans :=
  antitone_nat_of_succ_le (f := fun n => cover (P.node n).spans) P.nested h

private theorem reaches (hδ : δ ≤ 7) (t : Icc (0 : ℝ) δ) :
    ∃ n, mass (P.node n).spans ≤ 7 - t.val := by
  obtain ⟨n,hn⟩ := P.empty
  exact ⟨n, by rw [hn]; exact sub_nonneg.mpr (t.prop.2.trans hδ)⟩

noncomputable def crossing (hδ : δ ≤ 7) (t : Icc (0 : ℝ) δ) : ℕ := by
  classical
  exact Nat.find (P.reaches hδ t)

theorem crossing_spec (hδ : δ ≤ 7) (t : Icc (0 : ℝ) δ) :
    mass (P.node (P.crossing hδ t)).spans ≤ 7 - t.val := by
  classical
  exact Nat.find_spec (P.reaches hδ t)

theorem crossing_mono (hδ : δ ≤ 7) : Monotone (P.crossing hδ) := by
  classical
  intro t u htu
  exact Nat.find_min' (P.reaches hδ t)
    ((P.crossing_spec hδ u).trans (sub_le_sub_left (show t.val ≤ u.val from htu) 7))

theorem crossing_error (hδ : δ ≤ 7) (hε : 0 ≤ ε) (t : Icc (0 : ℝ) δ) :
    |mass (P.node (P.crossing hδ t)).spans - (7 - t.val)| ≤ ε := by
  have hs := P.crossing_spec hδ t
  have hh : 7-t.val - ε ≤ mass (P.node (P.crossing hδ t)).spans := by
    classical
    cases hfind : P.crossing hδ t with
    | zero =>
      rw [P.full]
      linarith [t.prop.1]
    | succ n =>
      have hprev : ¬ mass (P.node n).spans ≤ 7 - t.val := by
        apply Nat.find_min (P.reaches hδ t)
        change n < P.crossing hδ t
        rw [hfind]
        exact Nat.lt_succ_self n
      have hstep := P.step n (by linarith [t.prop.2, lt_of_not_ge hprev])
      linarith [lt_of_not_ge hprev]
  rw [abs_of_nonpos (sub_nonpos.mpr hs)]
  linarith

end SmallStepPath

theorem chain_of_smallStepPaths {r : ℕ} {γ : PlanePath} (hγ : Continuous γ)
    {δ : ℝ} (hδ : δ ≤ 7) (hp : ∀ ε > 0, Nonempty (SmallStepPath r γ δ ε)) :
    ∃ S : Icc (0 : ℝ) δ → Layout 7 r,
      (∀ t, mass (S t).spans = 7 - t.val) ∧
      (∀ t, displacement γ (S t).spans = 0) ∧
      (∀ ⦃t u⦄, t ≤ u → cover (S u).spans ⊆ cover (S t).spans) := by
  classical
  let e (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hepos (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let P (n : ℕ) := Classical.choice (hp (e n) (hepos n))
  let A := Icc (0 : ℝ) δ → Layout 7 r
  let seq : ℕ → A := fun n t => (P n).node ((P n).crossing hδ t)
  obtain ⟨S,hS⟩ := exists_clusterPt_of_compactSpace (Filter.map seq atTop)
  have limit_closed {U : Set A} (hc : IsClosed U) (hm : ∀ᶠ n in atTop, seq n ∈ U) :
      S ∈ U := by
    rw [← hc.closure_eq]
    exact hS.mem_closure_of_mem U (show U ∈ Filter.map seq atTop from hm)
  have eventually_small (d : ℝ) (hd : 0 < d) : ∀ᶠ n in atTop, e n ≤ d := by
    have hh : ∀ᶠ n in atTop, e n < d := he (gt_mem_nhds hd)
    exact hh.mono (fun _ h => h.le)
  refine ⟨S, ?_, ?_, ?_⟩
  · intro t
    have hm : Continuous (fun B : A => mass (B t).spans) :=
      (continuous_mass Layout.continuous_spans).comp (continuous_apply t)
    by_contra hne
    let d := |mass (S t).spans - (7 - t.val)| / 2
    have hd : 0 < d := div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num)
    have hc : IsClosed {B : A | |mass (B t).spans - (7 - t.val)| ≤ d} :=
      isClosed_le (hm.sub continuous_const).abs continuous_const
    have hl := limit_closed hc ((eventually_small d hd).mono fun n hn =>
      ((P n).crossing_error hδ (hepos n).le t).trans hn)
    change |mass (S t).spans - (7 - t.val)| ≤ d at hl
    dsimp [d] at hl hd
    linarith
  · intro t
    have hc : Continuous (fun B : A => displacement γ (B t).spans) :=
      (continuous_displacement hγ Layout.continuous_spans).comp (continuous_apply t)
    by_contra hne
    let d := ‖displacement γ (S t).spans‖ / 2
    have hd : 0 < d := div_pos (norm_pos_iff.mpr hne) (by norm_num)
    have hc' : IsClosed {B : A | ‖displacement γ (B t).spans‖ ≤ d} :=
      isClosed_le hc.norm continuous_const
    have hl := limit_closed hc' ((eventually_small d hd).mono fun n hn =>
      ((P n).balance ((P n).crossing hδ t)).trans hn)
    change ‖displacement γ (S t).spans‖ ≤ d at hl
    dsimp [d] at hl hd
    linarith
  · intro t u htu
    have hc : IsClosed {B : A | cover (B u).spans ⊆ cover (B t).spans} := by
      change IsClosed ((fun B : A => (B u,B t)) ⁻¹'
        {pq : Layout 7 r × Layout 7 r | cover pq.1.spans ⊆ cover pq.2.spans})
      exact (Layout.isClosed_subset (T := 7) (r := r)).preimage
        ((continuous_apply u).prodMk (continuous_apply t))
    exact limit_closed hc (Eventually.of_forall fun n =>
      (P n).nested_le ((P n).crossing_mono hδ htu))

end WellNestedWordProblem.MCFG.RankThree

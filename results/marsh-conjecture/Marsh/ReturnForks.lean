import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Sampling an indexed-grammar cut tree

The root retains mass `1`. A step from a nearly full nonleaf can retain all but
`ε` of the parent's mass. One descending chain then samples *all* loss levels
in `[0,T]` with overshoot at most `ε`. Heights and arities may vary between
input trees. `sample_tree_family` assumes that the leaf and step bounds tend to zero.
`sample_from_return_forks` derives the step bound from individual light-child
estimates, exact mass splits, the fixed set of labels and two long-return
estimates. `bounded_long_returns` proves one of those estimates from a radial
chord inequality and a diverging length cutoff.

The passage from an indexed derivation to these data, the analytic estimate
for sublinear unbounded lattice displacements, and compactness of the sampled
arc families are separate obligations. `CutTree.individual_containment` lifts
individual-arc containment on edges to arbitrary sampled nodes.
-/
namespace Marsh.ReturnForks

open Filter
open scoped Topology BigOperators

universe u v

/-- A decreasing natural height is enough. No uniform depth or arity is required. -/
structure CutTree (Node : Type u) where
  root : Node
  Child : Node → Node → Prop
  height : Node → ℕ
  lower : ∀ {x y}, Child x y → height y < height x
  mass : Node → ℝ
  root_mass : mass root = 1
  mass_mono : ∀ {x y}, Child x y → mass y ≤ mass x

namespace CutTree

variable {Node : Type u} (D : CutTree Node)

def loss (x : Node) : ℝ := 1 - D.mass x

abbrev Below (x y : Node) : Prop := Relation.ReflTransGen D.Child x y

/-- `x` is a leaf when it has no child. -/
def Leaf (x : Node) : Prop := ∀ y, ¬ D.Child x y

/-- This hypothesis concerns one edge, only for nearly full internal nodes. -/
def HasHeavyChild (T ε : ℝ) : Prop :=
  ∀ x, D.loss x < T → ¬ D.Leaf x → ∃ y, D.Child x y ∧ D.mass x - D.mass y ≤ ε

/-- Monotonicity of retained mass along every chain of actual children. -/
theorem mass_mono_below {x y : Node} (h : D.Below x y) : D.mass y ≤ D.mass x := by
  induction h with
  | refl => exact le_rfl
  | tail h hchild ih => exact (D.mass_mono hchild).trans ih

/-- The same statement works for discrete letter supports or sets of parameters. -/
theorem supports_nested {α : Type v} (support : Node → Set α)
    (hstep : ∀ {x y}, D.Child x y → support y ⊆ support x)
    {x y : Node} (h : D.Below x y) : support y ⊆ support x := by
  induction h with
  | refl => exact Set.Subset.rfl
  | tail h hchild ih => exact (hstep hchild).trans ih

/-- Every old interval fits inside one later interval, even if intervals touch. -/
theorem individual_containment {α : Type v} (pieces : Node → Set (Set α))
    (hstep : ∀ {x y}, D.Child x y → ∀ I ∈ pieces x, ∃ J ∈ pieces y, I ⊆ J)
    {x y : Node} (h : D.Below x y) : ∀ I ∈ pieces x, ∃ J ∈ pieces y, I ⊆ J := by
  induction h with
  | refl => exact fun I hI => ⟨I, hI, Set.Subset.rfl⟩
  | tail h hchild ih =>
    intro I hI
    obtain ⟨J, hJ, hIJ⟩ := ih I hI
    obtain ⟨K, hK, hJK⟩ := hstep hchild J hJ
    exact ⟨K, hK, hIJ.trans hJK⟩

/-- Starting at any node, we may stop at once if it already exceeds the target.
Otherwise the last edge of the descent bounds the overshoot. -/
private theorem sample_from {T ε : ℝ} (hh : D.HasHeavyChild T ε)
    (hleaf : ∀ x, D.Leaf x → T ≤ D.loss x) (x : Node) :
    ∃ f : Set.Icc (0 : ℝ) T → Node,
      (∀ t, D.Below x (f t)) ∧
      (∀ s t, s ≤ t → D.Below (f s) (f t)) ∧
      (∀ t, t.val ≤ D.loss (f t) ∧ D.loss (f t) ≤ max (D.loss x) (t.val + ε)) := by
  classical
  induction hn : D.height x using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases hend : T ≤ D.loss x
    · exact ⟨fun _ => x, fun _ => .refl, fun _ _ _ => .refl,
        fun t => ⟨t.property.2.trans hend, le_max_left _ _⟩⟩
    · have hx : D.loss x < T := lt_of_not_ge hend
      obtain ⟨y, hxy, hdrop⟩ := hh x hx (fun h => hend (hleaf x h))
      have hy : D.height y < n := hn ▸ D.lower hxy
      obtain ⟨g, hg, hgmono, hgerr⟩ := ih (D.height y) hy y rfl
      let f (t : Set.Icc (0 : ℝ) T) : Node := if t.val ≤ D.loss x then x else g t
      have hbelow (t : Set.Icc (0 : ℝ) T) : D.Below x (f t) := by
        dsimp [f]
        split_ifs
        · exact .refl
        · exact (Relation.ReflTransGen.single hxy).trans (hg t)
      refine ⟨f, hbelow, ?_, ?_⟩
      · intro s t hst
        by_cases hs : s.val ≤ D.loss x
        · simpa only [f, ite_eq_left hs] using hbelow t
        · have ht : ¬ t.val ≤ D.loss x := fun ht => hs (le_trans hst ht)
          simpa only [f, ite_eq_right hs, ite_eq_right ht] using hgmono s t hst
      · intro t
        by_cases ht : t.val ≤ D.loss x
        · simpa only [f, ite_eq_left ht] using And.intro ht (le_max_left (D.loss x) (t.val + ε))
        · simp only [f, ite_eq_right ht]
          refine ⟨(hgerr t).1, (hgerr t).2.trans ?_⟩
          have hyt : D.loss y ≤ t.val + ε := by
            change 1 - D.mass y ≤ t.val + ε
            change ¬ t.val ≤ 1 - D.mass x at ht
            linarith
          exact (max_le hyt le_rfl).trans (le_max_right _ _)

/-- One chain covers all targets simultaneously. No factor depending on the
number of sampled levels, the length of a branch, or the arity appears. -/
theorem sample_levels {T ε b : ℝ} (hε : 0 ≤ ε) (hb : b ≤ 1 - T)
    (hleaf : ∀ x, D.Leaf x → D.mass x ≤ b) (hh : D.HasHeavyChild T ε) :
    ∃ f : Set.Icc (0 : ℝ) T → Node,
      (∀ s t, s ≤ t → D.Below (f s) (f t)) ∧
      (∀ t, t.val ≤ D.loss (f t) ∧ D.loss (f t) ≤ t.val + ε) := by
  have hl (x : Node) (h : D.Leaf x) : T ≤ D.loss x := by
    dsimp [loss]
    linarith [hleaf x h]
  obtain ⟨f, _, hmono, herr⟩ := D.sample_from hh hl D.root
  refine ⟨f, hmono, fun t => ⟨(herr t).1, (herr t).2.trans ?_⟩⟩
  have hroot : D.loss D.root = 0 := by simp [loss, D.root_mass]
  rw [hroot]
  exact max_le (add_nonneg t.property.1 hε) le_rfl

end CutTree

/-- When leaf mass and single-step loss vanish, the selected mass converges to
its target uniformly over *every* real target at once, in particular on any
finite or rational grid. Nodes at different levels remain comparable within
the same input tree. No diagonal argument about limiting intervals is used. -/
theorem sample_tree_family {Node : ℕ → Type u} (D : ∀ n, CutTree (Node n))
    {T : ℝ} (hT : T < 1) {b ε : ℕ → ℝ}
    (hb : Tendsto b atTop (𝓝 0)) (hε : Tendsto ε atTop (𝓝 0)) (hεpos : ∀ n, 0 ≤ ε n)
    (hleaf : ∀ n x, (D n).Leaf x → (D n).mass x ≤ b n)
    (hh : ∀ n, (D n).HasHeavyChild T (ε n)) :
    ∃ f : (n : ℕ) → Set.Icc (0 : ℝ) T → Node n,
      (∀ n s t, s ≤ t → (D n).Below (f n s) (f n t)) ∧
      (∀ᶠ n in atTop, ∀ t, t.val ≤ (D n).loss (f n t) ∧ (D n).loss (f n t) ≤ t.val + ε n) ∧
      TendstoUniformly (fun n t => (D n).loss (f n t)) (fun t => t.val) atTop := by
  classical
  have hex (n : ℕ) : ∃ g : Set.Icc (0 : ℝ) T → Node n,
      (∀ s t, s ≤ t → (D n).Below (g s) (g t)) ∧
      (b n ≤ 1 - T → ∀ t, t.val ≤ (D n).loss (g t) ∧ (D n).loss (g t) ≤ t.val + ε n) := by
    by_cases hn : b n ≤ 1 - T
    · obtain ⟨g, hmono, hbounds⟩ := (D n).sample_levels (hεpos n) hn (hleaf n) (hh n)
      exact ⟨g, hmono, fun _ => hbounds⟩
    · exact ⟨fun _ => (D n).root, fun _ _ _ => .refl, fun h => (hn h).elim⟩
  choose f hmono hbound using hex
  have hg : ∀ᶠ n in atTop, b n ≤ 1 - T := (hb.eventually_lt_const (sub_pos.mpr hT)).mono
    fun _ h => h.le
  refine ⟨f, hmono, hg.mono (fun n h => hbound n h), Metric.tendstoUniformly_iff.mpr ?_⟩
  intro d hd
  filter_upwards [hg, hε.eventually_lt_const hd] with n hn hstep t
  obtain ⟨hl, hu⟩ := hbound n hn t
  rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hl)]
  linarith

/-- In a push, `upper` is the mass retained by the child processing the new
stack symbol; `m i` is the mass retained by a child continuing after its long
return. Only the returns in `counted` use the individual fork bound. All
others consume at most `dust` *in total*. The size of the full return family
therefore does not appear in the bound. The light-side estimates for both an
arc and its complement are exact hypotheses on the geometric fork estimate. -/
theorem push_heavy_child {ι : Type u} [DecidableEq ι] {V : Type v} [SeminormedAddCommGroup V]
    (returns counted : Finset ι) (hsub : counted ⊆ returns) (m : ι → ℝ) (v : ι → V)
    (p upper K η E dust : ℝ) (d : V) (hK : 0 ≤ K) (hcutoff : 2 * η ≤ E)
    (hp : ‖d‖ ≤ η) (hm : ∀ i ∈ returns, ‖v i‖ ≤ η)
    (hsplit : p = upper + ∑ i ∈ returns, m i)
    (hdust : ∑ i ∈ returns \ counted, m i ≤ dust)
    (harc : ∀ i ∈ returns, m i ≤ p / 2 → ‖v i‖ ≤ E → m i ≤ K * ‖v i‖)
    (hcomp : ∀ i ∈ returns, p - m i ≤ p / 2 → ‖d - v i‖ ≤ E → p - m i ≤ K * ‖d - v i‖) :
    let bound := max (K * (2 * η)) ((counted.card : ℝ) * (K * η) + dust)
    p - upper ≤ bound ∨ ∃ i ∈ returns, p - m i ≤ bound := by
  dsimp only
  have hη : 0 ≤ η := (norm_nonneg d).trans hp
  by_cases hmajor : ∃ i ∈ returns, p / 2 < m i
  · obtain ⟨i, hi, hiMass⟩ := hmajor
    have hv : ‖d - v i‖ ≤ 2 * η := (norm_sub_le _ _).trans (by linarith [hm i hi])
    have hloss := hcomp i hi (by linarith) (hv.trans hcutoff)
    exact Or.inr ⟨i, hi, hloss.trans ((mul_le_mul_of_nonneg_left hv hK).trans (le_max_left ..))⟩
  · have hlight (i : ι) (hi : i ∈ counted) : m i ≤ K * η := by
      have hj := hsub hi
      have hmass : m i ≤ p / 2 := le_of_not_gt (fun h => hmajor ⟨i, hj, h⟩)
      have hv := hm i hj
      exact (harc i hj hmass (hv.trans (by linarith))).trans (mul_le_mul_of_nonneg_left hv hK)
    have hsum : ∑ i ∈ counted, m i ≤ (counted.card : ℝ) * (K * η) := by
      simpa only [nsmul_eq_mul] using counted.sum_le_card_nsmul m (K * η) hlight
    have hpartition := Finset.sum_sdiff (f := m) hsub
    left
    apply le_trans _ (le_max_right _ _)
    linarith

/-- If each selected arc has length at least `c` and costs at most `μ`, its
family costs at most `μ/c` when the total length is at most one. -/
private theorem mass_of_long_arcs {ι : Type u} (s : Finset ι) (w m : ι → ℝ)
    {c μ : ℝ} (hc : 0 < c) (hμ : 0 ≤ μ)
    (htot : ∑ i ∈ s, w i ≤ 1) (hw : ∀ i ∈ s, c ≤ w i) (hm : ∀ i ∈ s, m i ≤ μ) :
    ∑ i ∈ s, m i ≤ μ / c := by
  apply (le_div_iff₀ hc).mpr
  calc
    (∑ i ∈ s, m i) * c = ∑ i ∈ s, m i * c := Finset.sum_mul ..
    _ ≤ ∑ i ∈ s, μ * w i := Finset.sum_le_sum fun i hi =>
      (mul_le_mul_of_nonneg_right (hm i hi) hc.le).trans (mul_le_mul_of_nonneg_left (hw i hi) hμ)
    _ = μ * ∑ i ∈ s, w i := (Finset.mul_sum ..).symm
    _ ≤ μ := by simpa using mul_le_mul_of_nonneg_left htot hμ

/-- The three displacement regimes for one fixed nonterminal label. Here `d`
is the unscaled displacement norm. `u` is the normalized norm in units in
which any return length bounds `u` from above. All entries of `s n` are
already long enough to pass the moving threshold in the input tree.

`hbounded` is the short-or-almost-full alternative after this threshold.
`hmid` is the equal-small-chord length estimate for arcs of length at most a
half. Under those two geometric inputs, *any number* of individually light
children of one label have vanishing total retained mass. -/
theorem light_returns_one_label {ι : Type u} (s : ℕ → Finset ι) (w m : ℕ → ι → ℝ)
    (d u μ : ℕ → ℝ) (hu : ∀ n, u n ∈ Set.Icc 0 1) (hμ : Tendsto μ atTop (𝓝 0))
    (hμpos : ∀ n, 0 ≤ μ n) (htot : ∀ n, ∑ i ∈ s n, w n i ≤ 1)
    (hsize : ∀ n, ∀ i ∈ s n, u n ≤ w n i)
    (hm : ∀ n, ∀ i ∈ s n, 0 ≤ m n i ∧ m n i ≤ μ n ∧ m n i ≤ w n i)
    (hbounded : ∀ (k : ℕ → ℕ), Tendsto k atTop atTop → ∀ M : ℝ, (∀ n, d (k n) ≤ M) →
      ∀ᶠ n in atTop, ∀ i ∈ s (k n), (1:ℝ)/2 ≤ w (k n) i)
    (hmid : ∀ (k : ℕ → ℕ), Tendsto k atTop atTop → Tendsto (d ∘ k) atTop atTop →
      Tendsto (u ∘ k) atTop (𝓝 0) →
      Tendsto (fun n => ∑ i ∈ (s (k n)).filter (fun i => w (k n) i ≤ 1/2), w (k n) i)
        atTop (𝓝 0)) :
    Tendsto (fun n => ∑ i ∈ s n, m n i) atTop (𝓝 0) := by
  classical
  have hnon (n : ℕ) : 0 ≤ ∑ i ∈ s n, m n i := Finset.sum_nonneg fun i hi => (hm n i hi).1
  have hfloor (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (c : ℝ) (hc : 0 < c)
      (hg : ∀ᶠ n in atTop, ∀ i ∈ s (k n), c ≤ w (k n) i) :
      Tendsto (fun n => ∑ i ∈ s (k n), m (k n) i) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun n => hnon (k n)) (hg.mono fun n hn =>
      mass_of_long_arcs _ _ _ hc (hμpos _) (htot _) hn (fun i hi => (hm _ i hi).2.1))
    simpa using (hμ.comp hk).div_const c
  apply Filter.tendsto_of_subseq_tendsto
  intro a ha
  obtain ⟨v, hv, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq fun j => hu (a j)
  let k := a ∘ φ
  have hk : Tendsto k atTop atTop := ha.comp hφ.tendsto_atTop
  have huLim : Tendsto (u ∘ k) atTop (𝓝 v) := hlim
  by_cases hv0 : v = 0
  · subst v
    by_cases hd : Tendsto (d ∘ k) atTop atTop
    · refine ⟨φ, ?_⟩
      have hshort := hmid k hk hd huLim
      have hsplit (n : ℕ) : ∑ i ∈ s n, m n i ≤
          (∑ i ∈ (s n).filter (fun i => w n i ≤ 1/2), w n i) + μ n / (1/2) := by
        let short := (s n).filter (fun i => w n i ≤ 1/2)
        let big := (s n).filter (fun i => ¬w n i ≤ 1/2)
        have hbig : big ⊆ s n := Finset.filter_subset ..
        have hbigW : ∑ i ∈ big, w n i ≤ 1 :=
          (Finset.sum_le_sum_of_subset_of_nonneg hbig (fun i hi _ => (hu n).1.trans (hsize n i hi))).trans (htot n)
        have hbigM : ∑ i ∈ big, m n i ≤ μ n / (1/2) :=
          mass_of_long_arcs _ _ _ (by norm_num) (hμpos n) hbigW
            (fun _ hi => (lt_of_not_ge (Finset.mem_filter.mp hi).2).le)
            (fun i hi => (hm n i (hbig hi)).2.1)
        have hshortM : ∑ i ∈ short, m n i ≤ ∑ i ∈ short, w n i :=
          Finset.sum_le_sum fun i hi => (hm n i (Finset.mem_filter.mp hi).1).2.2
        rw [← Finset.sum_filter_add_sum_filter_not (s n) (fun i => w n i ≤ 1/2)]
        exact add_le_add hshortM hbigM
      apply squeeze_zero' (Eventually.of_forall fun n => hnon (k n)) (Eventually.of_forall fun n => hsplit (k n))
      simpa using hshort.add ((hμ.comp hk).div_const (1/2))
    · rw [Filter.tendsto_atTop] at hd
      obtain ⟨M, hM⟩ := not_forall.mp hd
      obtain ⟨ψ, hψ, hsmall⟩ := Filter.exists_seq_forall_of_frequently (Filter.not_eventually.mp hM)
      have hkb : Tendsto (k ∘ ψ) atTop atTop := hk.comp hψ
      refine ⟨φ ∘ ψ, hfloor (k ∘ ψ) hkb (1/2) (by norm_num) ?_⟩
      exact hbounded _ hkb M fun n => (lt_of_not_ge (hsmall n)).le
  · have hvpos : 0 < v := lt_of_le_of_ne hv.1 (Ne.symm hv0)
    have he : ∀ᶠ n in atTop, v / 2 < u (k n) := huLim.eventually_const_lt (by linarith)
    exact ⟨φ, hfloor k hk (v/2) (by linarith) (he.mono fun n hn i hi => hn.le.trans (hsize _ i hi))⟩

/-- The long returns of one nonterminal at one push, normalized to a word of
length one. The same index set is used for lengths and retained masses. -/
structure LongReturns where
  index : Finset ℕ
  width : ℕ → ℝ
  retained : ℕ → ℝ
  latticeNorm : ℝ
  normalizedNorm : ℝ
  normalized_range : normalizedNorm ∈ Set.Icc 0 1
  normalized_le : ∀ i ∈ index, normalizedNorm ≤ width i
  width_sum : ∑ i ∈ index, width i ≤ 1
  retained_nonneg : ∀ i ∈ index, 0 ≤ retained i
  retained_le : ∀ i ∈ index, retained i ≤ width i

namespace LongReturns

def total (r : LongReturns) : ℝ := ∑ i ∈ r.index, r.retained i

/-- The geometric inputs for a single label, stable under reindexing. -/
structure ChordEstimates (r : ℕ → LongReturns) : Prop where
  bounded : ∀ k : ℕ → ℕ, Tendsto k atTop atTop → ∀ M : ℝ, (∀ n, (r (k n)).latticeNorm ≤ M) →
    ∀ᶠ n in atTop, ∀ i ∈ (r (k n)).index, 1/2 ≤ (r (k n)).width i
  intermediate : ∀ k : ℕ → ℕ, Tendsto k atTop atTop →
    Tendsto (fun n => (r (k n)).latticeNorm) atTop atTop →
    Tendsto (fun n => (r (k n)).normalizedNorm) atTop (𝓝 0) →
    Tendsto (fun n => ∑ i ∈ (r (k n)).index.filter (fun i => (r (k n)).width i ≤ 1/2),
      (r (k n)).width i) atTop (𝓝 0)

theorem total_tendsto_zero (r : ℕ → LongReturns) (hgeom : ChordEstimates r)
    {μ : ℕ → ℝ} (hμ : Tendsto μ atTop (𝓝 0)) (hμpos : ∀ n, 0 ≤ μ n)
    (hlight : ∀ n, ∀ i ∈ (r n).index, (r n).retained i ≤ μ n) :
    Tendsto (fun n => (r n).total) atTop (𝓝 0) :=
  light_returns_one_label _ _ _ (fun n => (r n).latticeNorm) _ _ (fun n => (r n).normalized_range) hμ hμpos
    (fun n => (r n).width_sum) (fun n => (r n).normalized_le)
    (fun n i hi => ⟨(r n).retained_nonneg i hi, hlight n i hi, (r n).retained_le i hi⟩)
    hgeom.bounded hgeom.intermediate

end LongReturns

/-- The upper child of a push retains all but `o(1)` of the parent mass whenever
all lower children are light. Only the number of *labels* is fixed. -/
theorem push_upper_drop_tends_to_zero {Label : Type u} [Fintype Label]
    (r : Label → ℕ → LongReturns) (hgeom : ∀ B, LongReturns.ChordEstimates (r B))
    {μ : ℕ → ℝ} (hμ : Tendsto μ atTop (𝓝 0)) (hμpos : ∀ n, 0 ≤ μ n)
    (hlight : ∀ B n, ∀ i ∈ (r B n).index, (r B n).retained i ≤ μ n)
    (parent upper : ℕ → ℝ) (hsplit : ∀ n, parent n - upper n = ∑ B, (r B n).total) :
    Tendsto (fun n => parent n - upper n) atTop (𝓝 0) := by
  simp_rw [hsplit]
  have h := tendsto_finsetSum Finset.univ fun B _ =>
    LongReturns.total_tendsto_zero (r B) (hgeom B) hμ hμpos (hlight B)
  simpa using h

/-- Turn the sequential argument at arbitrarily chosen near-full nodes into
one common vanishing bound for *all* nodes of each finite tree. It suffices
that each such sequence has a further subsequence and a sequence of actual
children with vanishing drop. In particular the child need not be fixed
before taking the subsequence. -/
theorem uniform_heavy_of_subsequences {Node : ℕ → Type u} [∀ n, Fintype (Node n)]
    (D : ∀ n, CutTree (Node n)) (T : ℝ)
    (hseq : ∀ k : ℕ → ℕ, Tendsto k atTop atTop → ∀ x : (n : ℕ) → Node (k n),
      (∀ n, (D (k n)).loss (x n) < T ∧ ¬ (D (k n)).Leaf (x n)) →
      ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧ ∃ y : (n : ℕ) → Node (k (j n)),
        (∀ n, (D (k (j n))).Child (x (j n)) (y n)) ∧
        Tendsto (fun n => (D (k (j n))).mass (x (j n)) - (D (k (j n))).mass (y n)) atTop (𝓝 0)) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ (∀ n, 0 ≤ ε n) ∧ ∀ n, (D n).HasHeavyChild T (ε n) := by
  classical
  have hbest (n : ℕ) (x : Node n) : ∃ y : Node n, ¬ (D n).Leaf x →
      (D n).Child x y ∧ ∀ z, (D n).Child x z → (D n).mass z ≤ (D n).mass y := by
    by_cases h : (D n).Leaf x
    · exact ⟨x, fun hn => (hn h).elim⟩
    · have hex : ∃ z, (D n).Child x z := by simpa [CutTree.Leaf] using h
      let children := Finset.univ.filter ((D n).Child x)
      have hne : children.Nonempty := by
        obtain ⟨z, hz⟩ := hex
        exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩⟩
      obtain ⟨y, hy, hmax⟩ := children.exists_max_image (D n).mass hne
      exact ⟨y, fun _ => ⟨(Finset.mem_filter.mp hy).2,
        fun z hz => hmax z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)⟩⟩
  choose best hbest using hbest
  let relevant (n : ℕ) (x : Node n) := (D n).loss x < T ∧ ¬ (D n).Leaf x
  let cost (n : ℕ) (x : Node n) : ℝ := if relevant n x then (D n).mass x - (D n).mass (best n x) else 0
  have hcost (n : ℕ) (x : Node n) : 0 ≤ cost n x := by
    dsimp [cost]
    split_ifs with h
    · exact sub_nonneg.mpr ((D n).mass_mono (hbest n x h.2).1)
    · exact le_rfl
  have hmax (n : ℕ) : ∃ x : Node n, ∀ z, cost n z ≤ cost n x := by
    obtain ⟨x, _, hx⟩ := Finset.univ.exists_max_image (cost n) ⟨(D n).root, Finset.mem_univ _⟩
    exact ⟨x, fun z => hx z (Finset.mem_univ _)⟩
  choose worst hworst using hmax
  let ε (n : ℕ) := cost n (worst n)
  refine ⟨ε, ?_, fun n => hcost n _, ?_⟩
  · apply Filter.tendsto_of_subseq_tendsto
    intro k hk
    by_cases hfreq : ∃ᶠ n in atTop, relevant (k n) (worst (k n))
    · obtain ⟨ψ, hψ, hp⟩ := Filter.exists_seq_forall_of_frequently hfreq
      obtain ⟨j, _, y, hy, hdrop⟩ := hseq (k ∘ ψ) (hk.comp hψ) (fun n => worst (k (ψ n))) hp
      refine ⟨ψ ∘ j, squeeze_zero' (Eventually.of_forall fun _ => hcost _ _) (Eventually.of_forall ?_) hdrop⟩
      intro n
      have h := hp (j n)
      simpa only [ε, cost, Function.comp_apply, ite_eq_left h] using
        sub_le_sub_left ((hbest _ _ h.2).2 _ (hy n)) ((D _).mass (worst _))
    · refine ⟨id, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [Filter.not_frequently.mp hfreq] with n hn
      simp only [ε, cost, id_eq, ite_eq_right hn]
  · intro n x hx hnl
    have hrel : relevant n x := ⟨hx, hnl⟩
    exact ⟨best n x, (hbest n x hnl).1, by simpa only [ε, cost, ite_eq_left hrel] using hworst n x⟩

/-- The bounded-displacement input follows from the radial chord lower bound
with bounded endpoint error, once the integer length threshold tends to
infinity. `N * min w (1-w)` is measured in unnormalized letter counts. -/
theorem bounded_long_returns {ι : Type u} (s : ℕ → Finset ι) (w : ℕ → ι → ℝ)
    (N cutoff d : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c) (hcut : Tendsto cutoff atTop atTop)
    (hlong : ∀ n, ∀ i ∈ s n, cutoff n ≤ N n * w n i)
    (hchord : ∀ n, ∀ i ∈ s n, N n * min (w n i) (1 - w n i) ≤ c * (d n + 1))
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (M : ℝ) (hM : ∀ n, d (k n) ≤ M) :
    ∀ᶠ n in atTop, ∀ i ∈ s (k n), 1/2 ≤ w (k n) i := by
  filter_upwards [(hcut.comp hk).eventually (eventually_gt_atTop (c * (M + 1)))] with n hn i hi
  by_contra! hw
  have hs := hchord (k n) i hi
  rw [min_eq_left (by linarith)] at hs
  have hmax : c * (d (k n) + 1) ≤ c * (M + 1) := mul_le_mul_of_nonneg_left (by linarith [hM n]) hc
  exact (not_lt_of_ge ((hlong _ i hi).trans (hs.trans hmax))) hn

/-- At an ordinary binary fork, the mass omitted by the heavy child is exactly
the mass of its lighter sibling. -/
theorem binary_heavy_child {p l r ε : ℝ} (hsplit : p = l + r)
    (hl : l ≤ p / 2 → l ≤ ε) (hr : r ≤ p / 2 → r ≤ ε) :
    p - l ≤ ε ∨ p - r ≤ ε := by
  by_cases h : l ≤ p / 2
  · exact Or.inr (by linarith [hl h])
  · exact Or.inl (by linarith [hr (by linarith)])

/-- A push whose lower children are all light. The `upper` field identifies
an actual child in the input tree. The mass split is over arbitrary finite
return lists at finitely many labels. -/
structure LightPush {Node : Type u} (D : CutTree Node) (x : Node) (Label : Type v)
    [Fintype Label] (μ : ℝ) where
  upper : Node
  child : D.Child x upper
  returns : Label → LongReturns
  light : ∀ B, ∀ i ∈ (returns B).index, (returns B).retained i ≤ μ
  split : D.mass x - D.mass upper = ∑ B, (returns B).total

/-- Assemble the two kinds of near-full forks, uniformize over all nodes,
and sample a common chain for every real level. `push n x` marks precisely
the nodes using the all-light push analysis. At an unmarked near-full internal
node `heasy` must give an actual child of drop at most `μ n` (ordinary fork,
unary rule, or one return heavier than half). The chord estimates are required
only for marked nodes that occur together along a sequence. -/
theorem sample_from_return_forks {Node : ℕ → Type u} [∀ n, Fintype (Node n)]
    {Label : Type v} [Fintype Label] (D : ∀ n, CutTree (Node n))
    {T : ℝ} (hT : T < 1) {b μ : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    (hμ : Tendsto μ atTop (𝓝 0)) (hμpos : ∀ n, 0 ≤ μ n)
    (hleaf : ∀ n x, (D n).Leaf x → (D n).mass x ≤ b n)
    (push : (n : ℕ) → (x : Node n) → Option (LightPush (D n) x Label (μ n)))
    (heasy : ∀ n x, (D n).loss x < T → ¬ (D n).Leaf x → push n x = none →
      ∃ y, (D n).Child x y ∧ (D n).mass x - (D n).mass y ≤ μ n)
    (hgeom : ∀ k : ℕ → ℕ, Tendsto k atTop atTop → ∀ x : (n : ℕ) → Node (k n),
      (∀ n, (D (k n)).loss (x n) < T ∧ ¬ (D (k n)).Leaf (x n)) →
      ∀ p : (n : ℕ) → LightPush (D (k n)) (x n) Label (μ (k n)),
      (∀ n, push (k n) (x n) = some (p n)) →
      ∀ B, LongReturns.ChordEstimates (fun n => (p n).returns B)) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ (∀ n, (D n).HasHeavyChild T (ε n)) ∧
      ∃ f : (n : ℕ) → Set.Icc (0 : ℝ) T → Node n,
        (∀ n s t, s ≤ t → (D n).Below (f n s) (f n t)) ∧
        (∀ᶠ n in atTop, ∀ t, t.val ≤ (D n).loss (f n t) ∧ (D n).loss (f n t) ≤ t.val + ε n) ∧
        TendstoUniformly (fun n t => (D n).loss (f n t)) (fun t => t.val) atTop := by
  classical
  apply Exists.elim (uniform_heavy_of_subsequences D T ?_)
  · rintro ε ⟨hε, hpos, hh⟩
    exact ⟨ε, hε, hh, sample_tree_family D hT hb hε hpos hleaf hh⟩
  · intro k hk x hx
    by_cases hp : ∃ᶠ n in atTop, ∃ p, push (k n) (x n) = some p
    · obtain ⟨j, hj, hall⟩ := Filter.exists_seq_forall_of_frequently hp
      choose p hmark using hall
      have hkj : Tendsto (k ∘ j) atTop atTop := hk.comp hj
      have hgeo := hgeom (k ∘ j) hkj (fun n => x (j n)) (fun n => hx (j n)) p hmark
      refine ⟨j, hj, fun n => (p n).upper, fun n => (p n).child, ?_⟩
      exact push_upper_drop_tends_to_zero (fun B n => (p n).returns B) hgeo
        (hμ.comp hkj) (fun _ => hμpos _) (fun B n => (p n).light B) _ _ (fun n => (p n).split)
    · have hnone : ∃ᶠ n in atTop, push (k n) (x n) = none := by
        apply Eventually.frequently
        filter_upwards [Filter.not_frequently.mp hp] with n hn
        cases he : push (k n) (x n) with
        | none => rfl
        | some p => exact False.elim (hn ⟨p, he⟩)
      obtain ⟨j, hj, hall⟩ := Filter.exists_seq_forall_of_frequently hnone
      choose y hchild hsmall using fun n => heasy _ _ (hx (j n)).1 (hx (j n)).2 (hall n)
      refine ⟨j, hj, y, hchild, squeeze_zero' (Eventually.of_forall ?_) (Eventually.of_forall hsmall)
        (hμ.comp (hk.comp hj))⟩
      exact fun n => sub_nonneg.mpr ((D _).mass_mono (hchild n))

#print axioms CutTree.sample_levels
#print axioms CutTree.individual_containment
#print axioms sample_tree_family
#print axioms push_heavy_child
#print axioms light_returns_one_label
#print axioms push_upper_drop_tends_to_zero
#print axioms uniform_heavy_of_subsequences
#print axioms bounded_long_returns
#print axioms binary_heavy_child
#print axioms sample_from_return_forks

end Marsh.ReturnForks

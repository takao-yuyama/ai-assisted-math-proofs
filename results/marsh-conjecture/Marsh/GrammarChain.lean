import Marsh.GridTiles
import Marsh.GridLimit
import Marsh.RadialFork

/-!
# A countable neutral chain from sampled vertices of actual Aho derivations

One tail of the balanced word sequence makes every sampled deficit at most
one half, simultaneously for all observation times. On this tail the actual
occurrence configurations have uniformly small residual, relative endpoint
error on every ordinary return row, and at most one exterior tile.
-/
namespace Marsh.GrammarChain

open Set Filter
open scoped Topology BigOperators
open Marsh.ReturnReplay Marsh.MarkedDerivation Marsh.ConcreteSupports Marsh.GrammarCutTree
open Marsh.ReturnRadial Marsh.ReturnGap Marsh.MarkedGap Marsh.MarkedNeutrality
open Marsh.ReturnForks Marsh.DyadicEqualChords Marsh.EqualChordMass Marsh.GridTrace
open Marsh.TypedCompactness Marsh.RadiusPerturbations Marsh.GeometricInduction Marsh.GridTiles

universe u v w
variable {N : Type u} {F : Type v} {T : Type w} {G : Grammar N F T}

/-- Balanced conservation closes the actual full grid. -/
theorem reads_closed {start : N} {g : GridWord} {word : List T} {letter : T → Plane}
    (d : Tree G start [] word) (read : Reads g letter word)
    (sound : ∀ w, Derives G start [] w → displacement letter w = 0) :
    g.point g.size = g.point 0 := by
  rw [read.prefix_value _ le_rfl,read.prefix_value _ (Nat.zero_le _),← read.length,List.take_length,
    List.take_zero, sound _ d.derives]
  rfl

/-- The relative vertex-error bound used on every ordinary (long) return. -/
theorem relative_cost {n H : ℝ} (hn : 0 < n) (hH : 0 < H) {α C w : ℝ}
    (hα : 0 < α) (hC : 0 ≤ C) (span : H/n ≤ w) :
    2*(C/(α*n)) ≤ (2*C/(α*H))*w := by
  have he : 0 ≤ 2*C/(α*H) := by positivity
  calc
    2*(C/(α*n)) = (2*C/(α*H))*(H/n) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left span he

/-- The grammar, digitized test words, and comparable sampled vertices
supply the full finite-type chain on the fixed unperturbed radial curve. -/
theorem sampled_chain [Fintype N] [Finite F] [Finite T] {start : N}
    {Q η : ℝ} {r : ℝ → ℝ} (profile : Profile Q η r) {S : ℝ} (hS : S < 1/2)
    (A : RadialWords) (period : Function.Periodic A.radius 1)
    (background_eq : ∀ x ∈ Icc 0 2, radial (2*Real.pi) A.radius x = background r x)
    (letter : T → Plane) (unit : ∀ t, ‖letter t‖ ≤ 1)
    (sound : ∀ w, Derives G start [] w → displacement letter w = 0)
    (word : ℕ → List T) (d : ∀ n, Tree G start [] (word n))
    (read : ∀ n, Reads (A.grid n) letter (word n)) (positive : ∀ n, 0 < (word n).length)
    (f : (n : ℕ) → Icc (0:ℝ) S → Vertex (d n))
    (ordered : ∀ n s t, s ≤ t → (concreteTree (d n) (positive n) (A.cutoff n)).Below (f n s) (f n t))
    (converges : TendstoUniformly
      (fun n t => (concreteTree (d n) (positive n) (A.cutoff n)).loss (f n t)) (fun t => t.val) atTop) :
    HasChain (typeCount N) S (background r) := by
  classical
  let D n := concreteTree (d n) (positive n) (A.cutoff n)
  let B := radial (2*Real.pi) A.radius
  have periodic : Function.Periodic B 1 := Marsh.RadialFork.radial_periodic period
  let target (t : Observation S) : Icc (0:ℝ) S := ⟨time t,t.property.1.le,t.property.2.le⟩
  have uniform : ∀ᶠ n in atTop, ∀ t, (D n).loss (f n t) ≤ 1/2 := by
    filter_upwards [(Metric.tendstoUniformly_iff.mp converges) (1/2-S) (sub_pos.mpr hS)] with n hn t
    have close := hn t
    rw [Real.dist_eq,abs_lt] at close
    linarith [t.property.2]
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp uniform
  let k (n : ℕ) := max n n₀
  have grow : Tendsto k atTop atTop := tendsto_atTop_mono (fun n => le_max_left n n₀) tendsto_id
  choose occ at_node using fun n i => get_occurrence (d n) (read n) i
  let node (n : ℕ) (t : Observation S) := f (k n) (target t)
  let O (n : ℕ) (t : Observation S) := occ (k n) (node n t)
  have identify (n : ℕ) (t : Observation S) :
      loss (O n t) (A.cutoff (k n)) = (D (k n)).loss (node n t) :=
    loss_eq_node (O n t) (positive _) (read _) _ (at_node _ _) _
  have small (n : ℕ) (t : Observation S) : loss (O n t) (A.cutoff (k n)) ≤ 1/2 := by
    rw [identify]; exact hn₀ (k n) (le_max_right ..) (target t)
  have closed (n : ℕ) := reads_closed (d n) (read n) sound
  let g n := A.grid (k n)
  let H (n : ℕ) : ℝ := (max (A.cutoff (k n)) 1 : ℕ)
  have Hpos (n : ℕ) : 0 < H n := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_right ..))
  have Hgrow : Tendsto H atTop atTop := tendsto_atTop_mono (fun n => Nat.cast_le.mpr (le_max_left ..)) (A.cut_grow.comp grow)
  let err (n : ℕ) := A.error/(A.scale*(g n).size)
  let rel (n : ℕ) := 2*A.error/(A.scale*H n)
  have hsize : Tendsto (fun n => ((g n).size:ℝ)) atTop atTop := A.grow.comp grow
  have herr : Tendsto err atTop (𝓝 0) := tendsto_const_nhds.div_atTop (hsize.const_mul_atTop A.scale_pos)
  have hrel : Tendsto rel atTop (𝓝 0) := tendsto_const_nhds.div_atTop (Hgrow.const_mul_atTop A.scale_pos)
  let Z n := trace (g n) B A.scale
  let times (n : ℕ) (t : Observation S) := loss (O n t) (A.cutoff (k n))
  let residual (n : ℕ) (t : Observation S) :=
    -((A.scale*(g n).size)⁻¹ • displacement letter ((O n t).residual (A.cutoff (k n))))
  let snap (n : ℕ) (t : Observation S) : Configuration (typeCount N) shifts (Z n) (times n t) (residual n t) :=
    configuration (O n t) B A.scale (closed (k n)) sound _ (small n t)
  obtain ⟨ε,hε,bound⟩ := uniform_frontier_displacement A letter unit sound (fun n => (D n).root) occ
  have hres (t : Observation S) : Tendsto (fun n => residual n t) atTop (𝓝 0) := by
    have hb : Tendsto (fun n => ε (k n)/A.scale) atTop (𝓝 0) := by
      simpa using (hε.comp grow).div_const A.scale
    refine squeeze_zero_norm ?_ hb
    · intro n
      have hs := (g n).size_pos
      have ha := A.scale_pos
      have he : ‖residual n t‖ =
          (‖displacement letter ((O n t).residual (A.cutoff (k n)))‖/(g n).size)/A.scale := by
        dsimp only [residual]
        rw [norm_neg,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (mul_pos ha hs).le)]
        ring
      rw [he]
      exact div_le_div_of_nonneg_right (bound _ _) ha.le
  refine Marsh.GridLimit.grid_limit_chain profile Z err rel herr hrel ?_ ?_ times residual ?_ hres snap
    A.scale⁻¹ (inv_nonneg.mpr A.scale_pos.le) ?_ ?_ ?_
  · intro n
    exact div_nonneg (mul_nonneg (by norm_num) A.error_nonneg) (mul_pos A.scale_pos (Hpos n)).le
  · intro n x hx
    rw [← background_eq x hx]
    exact trace_close (g n) periodic A.scale_pos A.error_nonneg (A.fits (k n)) x
  · intro t
    exact ((converges.tendsto_at (target t)).comp grow).congr (fun n => (identify n t).symm)
  · intro n t i I hI
    exact row_cost (O n t) B A.scale_pos (closed _) hI
  · intro n t i
    rcases row_width (O n t) (A.cutoff (k n)) i with h | h
    · exact Or.inl h
    · right
      intro I hI
      exact relative_cost (g n).size_pos (Hpos n) A.scale_pos A.error_nonneg (h I hI)
  · intro s t hst
    apply Eventually.of_forall
    intro n
    apply nested_configurations
    intro I hI
    rw [show here (O n s) = pos (d (k n)) (node n s) from at_node _ _] at hI
    rw [show here (O n t) = pos (d (k n)) (node n t) from at_node _ _]
    exact ancestor_tile (d (k n)) (positive _) (ordered (k n) (target s) (target t) hst.le) hI

#print axioms sampled_chain

end Marsh.GrammarChain

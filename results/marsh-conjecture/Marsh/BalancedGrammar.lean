import Marsh.BalancedBlocks
import Marsh.MarkedGap
import Marsh.RadialFork
import Marsh.RadiusPerturbations

/-!
# Balanced radial words in a fixed normalized indexed grammar

The terminal alphabet consists of the three MIX letters. Every positive
balanced size occurs, and the grid values are the literal displacements of
the word prefixes. A profile on one closed turn is extended periodically
before it is supplied to the circle and sampling lemmas.
-/

namespace Marsh.BalancedGrammar

open Set Filter MeasureTheory BalancedBlocks ReturnReplay MarkedDerivation ReturnRadial
open ReturnGap MarkedGap EqualChordMass DyadicEqualChords RadiusPerturbations
open scoped Topology

instance : Fintype Letter where
  elems := {.a,.b,.c}
  complete x := by cases x <;> simp

def InMIX (w : List Letter) : Prop := w.count .a = w.count .c ∧ w.count .b = w.count .c

universe u v
variable {N : Type u} {F : Type v}

def RealizesMIX (G : Grammar N F Letter) (start : N) : Prop :=
  ∀ w, Derives G start [] w ↔ InMIX w

def letter : Letter → Plane
  | .a => (1,0)
  | .b => (0,1)
  | .c => (-1,-1)

theorem letter_unit (x : Letter) : ‖letter x‖ ≤ 1 := by
  cases x <;> norm_num [letter,Prod.norm_def]

theorem displacement_eq (w : List Letter) :
    displacement letter w = ((coord false w : ℝ),(coord true w : ℝ)) := by
  induction w with
  | nil => ext <;> simp [displacement,coord]
  | cons x w ih =>
    change letter x + displacement letter w = _
    rw [ih]
    cases x <;> ext <;> simp [letter,coord] <;> ring

theorem displacement_zero_iff (w : List Letter) : displacement letter w = 0 ↔ InMIX w := by
  rw [displacement_eq]
  simp [InMIX,coord,Prod.ext_iff,sub_eq_zero]

theorem sound_of_realizes {G : Grammar N F Letter} {start : N} (h : RealizesMIX G start) (w) :
    Derives G start [] w → displacement letter w = 0 :=
  fun d => (displacement_zero_iff w).mpr ((h w).mp d)

private def terminalLength : Rule N F Letter → ℕ
  | .finish _ w => w.length
  | _ => 0

theorem finish_cap_of_finite {G : Grammar N F Letter} (finiteRules : (Set.ofPred G).Finite) :
    ∃ M, ∀ a w, G (.finish a w) → w.length ≤ M := by
  classical
  refine ⟨finiteRules.toFinset.sup terminalLength,fun a w hw => ?_⟩
  exact Finset.le_sup (f := terminalLength) (b := Rule.finish a w) (finiteRules.mem_toFinset.mpr hw)

noncomputable def periodicRadius (r : ℝ → ℝ) (t : ℝ) : ℝ := r (Int.fract t)

theorem periodic (r : ℝ → ℝ) : Function.Periodic (periodicRadius r) 1 := by
  intro t
  simp [periodicRadius]

theorem periodic_eq {r : ℝ → ℝ} (ends : r 1 = r 0) {t : ℝ} (ht : t ∈ Icc 0 1) :
    periodicRadius r t = r t := by
  rcases lt_or_eq_of_le ht.2 with h | rfl
  · simp only [periodicRadius,Int.fract_eq_self.mpr ⟨ht.1,h⟩]
  · simp [periodicRadius,ends]

theorem periodic_positive {r : ℝ → ℝ} (pos : ∀ t ∈ Icc 0 1, 1 ≤ r t) (t : ℝ) :
    1 ≤ periodicRadius r t := pos _ ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩

theorem periodic_profile {Q η r} (h : Profile Q η r) : Profile Q η (periodicRadius r) where
  affine := by
    obtain ⟨p⟩ := h.affine
    refine ⟨⟨p.formulas,p.nontrivial,?_⟩⟩
    filter_upwards [p.local_eq,volume.ae_ne 0,volume.ae_ne 1] with x form hx₀ hx₁
    intro hx
    obtain ⟨v,hv,localForm⟩ := form hx
    refine ⟨v,hv,?_⟩
    filter_upwards [localForm,Ioo_mem_nhds (lt_of_le_of_ne hx.1 hx₀.symm) (lt_of_le_of_ne hx.2 hx₁)] with y formAt hy
    exact (periodic_eq h.ends ⟨hy.1.le,hy.2.le⟩).trans formAt
  ends := by simpa using periodic r 0
  positive t _ := periodic_positive h.positive t
  upper t ht := (periodic_eq h.ends ht).trans_le (h.upper t ht)
  lip a ha b hb hab := by simpa only [periodic_eq h.ends ha,periodic_eq h.ends hb] using h.lip a ha b hb hab

theorem eq_background {r : ℝ → ℝ} (ends : r 1 = r 0) {t : ℝ} (ht : t ∈ Icc 0 2) :
    radial (2*Real.pi) (periodicRadius r) t = background r t := by
  have eq : periodicRadius r t = liftRadius r t := by
    rw [lift_eq]
    by_cases first : t ≤ 1
    · simpa [wrap,first] using periodic_eq ends ⟨ht.1,first⟩
    · rw [← (periodic r).sub_eq t]
      simpa [wrap,first] using periodic_eq ends (t := t-1) ⟨by linarith,by linarith [ht.2]⟩
  simp only [background,radial,eq]

noncomputable def budget (Q η : ℝ) := Q+(1+η)*(2*Real.pi)

theorem budget_nonneg {Q η : ℝ} (hQ : 0 ≤ Q) (hη : 0 ≤ η) : 0 ≤ budget Q η := by
  unfold budget
  positivity

theorem radial_lip {Q η r} (h : Profile Q η r) (a : ℝ) (ha : a ∈ Icc 0 1) (b : ℝ)
    (hb : b ∈ Icc 0 1) (hab : a ≤ b) :
    ‖radial (2*Real.pi) r b - radial (2*Real.pi) r a‖ ≤ budget Q η*(b-a) := by
  simpa only [budget,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)] using
    radial_chord_upper (ω := 2*Real.pi) hab (h.abs_upper ha) (h.lip a ha b hb hab)

private theorem sqrt_grows : Tendsto (fun n : ℕ => (n+1).sqrt) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop (b*b)] with n hn
  exact Nat.le_sqrt.mpr (by omega)

private theorem sqrt_fraction : Tendsto (fun n : ℕ => ((n+1).sqrt:ℝ)/(3*(n+1:ℝ))) atTop (𝓝 0) := by
  have grow : Tendsto (fun n : ℕ => ((n+1).sqrt:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp sqrt_grows
  apply squeeze_zero' (Eventually.of_forall fun n => by positivity) (Eventually.of_forall ?_)
    (tendsto_inv_atTop_zero.comp grow)
  intro n
  have hk : (0:ℝ) < ((n+1).sqrt:ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_sqrt.mpr (by omega : 1*1 ≤ n+1))
  have sq : ((n+1).sqrt:ℝ)*((n+1).sqrt:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast Nat.sqrt_le (n+1)
  change _ ≤ (((n+1).sqrt:ℝ))⁻¹
  rw [← one_div,div_le_div_iff₀ (by positivity) hk]
  linarith [show (0:ℝ) ≤ n from Nat.cast_nonneg n]

/-- The concrete words, their successful trees, and the grid family on a
single given profile. The alphabet, grammar, and empty initial stack are
fixed throughout the family. -/
structure SampleWords (G : Grammar N F Letter) (start : N) (r : ℝ → ℝ) where
  data : RadialWords
  radius_eq : data.radius = periodicRadius r
  word : ℕ → List Letter
  tree : ∀ n, Tree G start [] (word n)
  read : ∀ n, Reads (data.grid n) letter (word n)
  size : ∀ n, (data.grid n).size = 3*(n+1)

noncomputable def samplesOfRealizesMIX {G : Grammar N F Letter} {start : N}
    (generates : RealizesMIX G start) {Q η r} (profile : Profile Q η r)
    (hQ : 0 ≤ Q) (hη : 0 ≤ η) : SampleWords G start r := by
  classical
  let γ := radial (2*Real.pi) (periodicRadius r)
  let K := budget Q η
  have hp := periodic_profile profile
  have hK := budget_nonneg hQ hη
  have closed : γ 1 = γ 0 := by simpa [γ] using RadialFork.radial_periodic (periodic r) 0
  have lip (s : ℝ) (hs : s ∈ Icc 0 1) (t : ℝ) (ht : t ∈ Icc 0 1) :
      ‖γ s-γ t‖ ≤ K*|s-t| := by
    rcases le_total s t with le|le
    · rw [norm_sub_rev,abs_of_nonpos (sub_nonpos.mpr le),neg_sub]
      exact radial_lip hp _ hs _ ht le
    · rw [abs_of_nonneg (sub_nonneg.mpr le)]
      exact radial_lip hp _ ht _ hs le
  choose w length ha hb hc step fits using
    fun n : ℕ => balanced_all_lengths γ hK closed lip (Nat.succ_pos n)
  let grid (n : ℕ) : GridWord := {
    size := (w n).length
    point := latticePoint (w n)
    positive := by rw [length]; omega
    step := step n }
  let data : RadialWords := {
    grid := grid, cutoff := fun n => (n+1).sqrt, radius := periodicRadius r
    lipBound := K, scale := scale K, error := 18
    scale_pos := scale_pos hK, error_nonneg := by norm_num
    pieces := hp.affine.some, positive := hp.positive, lip := radial_lip hp
    fits := fits
    grow := by
      have eq (n : ℕ) : ((grid n).size : ℝ) = 3*((n:ℝ)+1) := by dsimp [grid]; rw [length]; push_cast; ring
      simp_rw [eq]
      exact (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num)
    cut_grow := tendsto_natCast_atTop_atTop.comp sqrt_grows
    cut_fraction := by
      have eq (n : ℕ) : ((grid n).size : ℝ) = 3*((n:ℝ)+1) := by dsimp [grid]; rw [length]; push_cast; ring
      simp_rw [eq]
      exact sqrt_fraction }
  refine ⟨data,rfl,w,?_,?_,length⟩
  · intro n
    exact (tree_of_derives ((generates (w n)).mpr ⟨(ha n).trans (hc n).symm,(hb n).trans (hc n).symm⟩)).some
  · intro n
    exact ⟨rfl,fun j _ => (displacement_eq ((w n).take j)).symm⟩

#print axioms samplesOfRealizesMIX
#print axioms finish_cap_of_finite

end Marsh.BalancedGrammar

import Marsh.GeometricInduction
import Marsh.BalancedGrammar
import Marsh.ActualSampling
import Marsh.GrammarChain
import Marsh.AhoNormalization

/-! Marsh's conjecture for the three-letter MIX language. An indexed
grammar uses finite alphabets, a finite list of Aho productions, and
arbitrary-position rewriting of indexed sentential forms. -/

namespace Marsh

open Set Filter BalancedBlocks ReturnReplay
open scoped Topology

/-- A finite stack alphabet and a finite nonterminal alphabet cannot realize
MIX even if terminal productions are only assumed to have bounded lengths. -/
theorem not_realizesMIX {N F : Type*} [Fintype N] [Finite F]
    (G : Grammar N F Letter) (start : N) (M : ℕ)
    (cap : ∀ a v, G (.finish a v) → v.length ≤ M) :
    ¬ BalancedGrammar.RealizesMIX G start := by
  classical
  intro generates
  let m := Fintype.card N
  let Q := GeometricInduction.budget m
  let L := BalancedGrammar.budget Q 1
  have hQ : 0 ≤ Q := GeometricInduction.budget_nonneg m
  have hL : 0 ≤ L := BalancedGrammar.budget_nonneg hQ (by norm_num)
  obtain ⟨raw⟩ := GridFork.exists_window hQ hL
  let W : GridFork.Window Q L := { raw with
    time := raw.time/2
    time_pos := half_pos raw.time_pos
    time_le := by linarith [raw.time_le,raw.time_pos]
    cost := by
      have h := mul_nonneg hL raw.time_pos.le
      linarith [raw.cost] }
  have short : W.time < 1/4 := by
    change raw.time/2 < 1/4
    linarith [raw.time_le]
  obtain ⟨r,profile,obstruction⟩ := GeometricInduction.radial_obstruction m
    W.time_pos short (show (0:ℝ) < 1 by norm_num)
  let S := BalancedGrammar.samplesOfRealizesMIX generates profile hQ (by norm_num)
  have positive (n : ℕ) : 0 < (S.word n).length := (S.read n).length ▸ (S.data.grid n).positive
  have period : Function.Periodic S.data.radius 1 := S.radius_eq ▸ BalancedGrammar.periodic r
  have periodicProfile := BalancedGrammar.periodic_profile profile
  have actualProfile : RadiusPerturbations.Profile Q 1 S.data.radius := S.radius_eq ▸ periodicProfile
  have lower (t : ℝ) : 1 ≤ S.data.radius t := by
    rw [S.radius_eq]
    exact BalancedGrammar.periodic_positive profile.positive t
  have identify (x : ℝ) (hx : x ∈ Icc 0 2) :
      EqualChordMass.radial (2*Real.pi) S.data.radius x = DyadicEqualChords.background r x := by
    rw [S.radius_eq]
    exact BalancedGrammar.eq_background profile.ends hx
  have sound := BalancedGrammar.sound_of_realizes generates
  obtain ⟨nodes,ordered,converges⟩ := ActualSampling.sample_actual_trees
    S.data BalancedGrammar.letter BalancedGrammar.letter_unit sound M cap S.word S.tree S.read
    hQ hL W lower period actualProfile.lip (BalancedGrammar.radial_lip actualProfile)
  have chain := GrammarChain.sampled_chain profile (show W.time < 1/2 by linarith)
    S.data period identify BalancedGrammar.letter BalancedGrammar.letter_unit sound
    S.word S.tree S.read positive nodes ordered converges
  exact obstruction (by simpa [GridTiles.typeCount,m] using chain)

/-- The three-letter equal-count language is not indexed. The semantics on
the left below is the reflexive transitive closure of ordinary Aho
sentential-form rewriting, starting with exactly one empty-stack symbol. -/
theorem not_generates_mix {N F : Type*} [Finite N] [Finite F]
    (G : AhoNormalization.AhoGrammar N F Letter) (start : N) :
    ¬ (∀ w, AhoNormalization.Generates G start [] w ↔ BalancedGrammar.InMIX w) := by
  classical
  let := Fintype.ofFinite N
  let := Fintype.ofFinite (AhoNormalization.State G)
  intro recognizes
  apply not_realizesMIX (AhoNormalization.Normal G) (AhoNormalization.original G start) 1
    (fun _ _ rule => AhoNormalization.terminal_bound rule)
  intro w
  exact (AhoNormalization.language_iff G start [] w).symm.trans (recognizes w)

/-- A sound indexed grammar omits at least one balanced word. -/
theorem exists_inMIX_not_generates {N F : Type*} [Finite N] [Finite F]
    (G : AhoNormalization.AhoGrammar N F Letter) (start : N)
    (sound : ∀ w, AhoNormalization.Generates G start [] w → BalancedGrammar.InMIX w) :
    ∃ w, BalancedGrammar.InMIX w ∧ ¬ AhoNormalization.Generates G start [] w := by
  classical
  by_contra! h
  exact not_generates_mix G start (fun w => ⟨sound w,h w⟩)

#print axioms not_realizesMIX
#print axioms not_generates_mix
#print axioms exists_inMIX_not_generates

end Marsh

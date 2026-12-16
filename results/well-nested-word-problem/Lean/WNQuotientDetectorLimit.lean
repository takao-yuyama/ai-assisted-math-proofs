import WNQuotientPeriodicCancellation
import Mathlib.Order.Filter.AtTopBot.Finset

/-! The stabilizers of individual detectors converge, on finite samples,
to the kernel of the action modulo almost-trivial automorphisms. An
arbitrarily long word in a cofinal family may be read at its own detector. -/
namespace WellNestedWordProblem.Quotient.DetectorLimit
open Filter WellNestedWordProblem.FixedAction WellNestedWordProblem.Quotient.FourBlockTransfer WellNestedWordProblem.NormalizerReduction
open scoped Filter
variable {G F K : Type} [Group G] [Group F] [Group K]

noncomputable def detector (ρ : F→*MulAut K) (A : Finset F) : K :=
  Classical.choose (quotient_detector ρ A)

theorem converges (ρ : F→*MulAut K) (g : F) :
    ∀ᶠ A : Finset F in atTop,g∈stabilizer ρ (detector ρ A) ↔ QuotientGroup.mk' (almost ρ) g=1 := by
  classical
  filter_upwards [eventually_ge_atTop ({g}:Finset F)] with A large
  exact Classical.choose_spec (quotient_detector ρ A) g (large (Finset.mem_singleton_self g))

theorem periodic {A B : Subgroup G} (norm : A≤Subgroup.normalizer (B:Set G)) (apart : Disjoint A B)
    (p : A) (unit : QuotientGroup.mk' (almost (action A B norm)) p=1) (pieces : List A)
    (multiplicity : Finset A→Nat→Nat) (back : Finset A→A)
    (accepted : ∃ᶠ S : Finset A in atTop,
      let t := detector (action A B norm) S
      let u := WellNestedWordProblem.Quotient.PeriodicCancellation.expand p (multiplicity S) pieces
      (u:G)*(t:G)*(back S:G)*(t:G)⁻¹=1) :
    QuotientGroup.mk' (almost (action A B norm)) pieces.prod=1 := by
  let ρ := action A B norm
  exact WellNestedWordProblem.Quotient.PeriodicCancellation.extract (QuotientGroup.mk' (almost ρ))
    (fun s => stabilizer ρ (detector ρ s)) (converges ρ) p unit pieces multiplicity
    (accepted.mono (fun s hs => ((four_blocks A B norm apart _ (back s) (detector ρ s)).mp hs).2))

#print axioms converges
#print axioms periodic
end WellNestedWordProblem.Quotient.DetectorLimit

import WellNestedWordProblem.RelativeSurfaceMaps.AtlasTermination

namespace WellNestedWordProblem.RelativeSurfaceMaps.Refinement
open MullerSchupp.GroupTree WellNestedWordProblem.BassSerre WellNestedWordProblem.BassSerre.CyclicVertex WNPlane.FreeFactors
open WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree WellNestedWordProblem.RelativeSurfaceMaps.CyclicDirections WellNestedWordProblem.RelativeSurfaceMaps.LeafQuotients
open WellNestedWordProblem.GraphPair.Whitehead
attribute [local instance] WNPlane.projectInstance

variable {B : Type} [Fintype B] [DecidableEq B]

/-- For fixed ambient rank and a fixed number of allowed terminal
marks, the relative complexity estimate supplies the required
uniform bound. No length bound for the marks or for edge generators
is required before the ambient directions stabilize. -/
theorem no_atlas_chain_of_rank (V : ℕ → Type) (t : ∀ i, Rooted (V i))
    (a : ∀ i, Action (FreeGroup B) (V i) (t i)) (A : ∀ i, Atlas (a i))
    (X : ∀ i, Orbit (a i) → Type) [∀ i o, Fintype (X i o)] [∀ i o, DecidableEq (X i o)]
    (basis : ∀ i o, Fix (a i) ((A i).domain.point o) ≃* FreeGroup (X i o))
    (noncyc : ∀ i (o : (A i).Old), ¬IsMulCommutative (Fix (a i) ((A i).domain.point o.val)))
    (nonisolated : ∀ i (c : (A i).Center), Nonempty (Ports (A i).domain c.val))
    {m : ℕ} (marks : ∀ i, Fin m → (A i).Center)
    (reduced : ∀ i (c : (A i).Center), degree (A i) c = 1 →
      Proper (A i) c ∨ c ∈ Set.range (marks i))
    (clean : ∀ i, (A i).DistinctCenters)
    (preserve : ∀ i, edgeSupport (a i) ⊆ edgeSupport (a (i + 1)))
    (drops : ∀ i H, Elliptic (a (i + 1)) H → Elliptic (a i) H)
    (lost : ∀ i, ∃ (v : V i) (old : (A i).side (orbitOf (a i) v) = true),
      ¬ Elliptic (a (i + 1)) (Fix (a i) v) ∧
        ¬ HasFreeSplitting (fun p =>
          ((basis i (orbitOf (a i) v)) ((A i).rim ⟨_, old⟩ p)).toWord)) : False := by
  apply no_atlas_chain V t a A X basis noncyc nonisolated (5 * Nat.card B + m) ?_ clean preserve drops lost
  intro i
  have geom := uniform_complexity (A i) (MulEquiv.refl (FreeGroup B)) (X i)
    (basis i) (noncyc i) (marks i) (nonisolated i) (reduced i)
  let _ := (A i).finite_orbits
  have sub : Nat.card (A i).Center ≤ Nat.card (Orbit (a i)) :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  rw [Nat.card_fin] at geom
  omega

#print axioms no_atlas_chain_of_rank
end WellNestedWordProblem.RelativeSurfaceMaps.Refinement

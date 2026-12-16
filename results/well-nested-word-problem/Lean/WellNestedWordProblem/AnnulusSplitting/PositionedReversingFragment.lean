import WellNestedWordProblem.AnnulusSplitting.ClippedCompactnessReposition
import WellNestedWordProblem.AnnulusSplitting.PerturbedAlternatingOrbit
import WellNestedWordProblem.AnnulusSplitting.ReversingClippedTrack

/-! A one-sided replacement on a compact fragment of an arbitrary
periodic placement, including placements obtained by perturbation. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.AnnulusSplitting.Presentation
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Classification

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusPositionedReversingFragment {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {m : Marking ev}
variable {a : G} {S : Set (V × Geometry.Schreier.Vertex a)}

local notation "Cover" => CosetCover v (1 : G)
local notation "D" => liftedGraph v (1 : G)
local notation "π" => projectRegularCutEdge v a

/-- A one-sided normal pattern whose markers lift to the actual cut
points in the positioned fragment. -/
structure PositionedOneSidedPatternOnFragment
    (r : RegularCutEdge v a S → EdgePosition) (g : G) (F : Set Cover) where
  weight : ℕ
  pattern : NormalType (LiftIncidence v (Geometry.Schreier.Vertex g)) (Fin weight)
  noncoorientable : pattern.Noncoorientable
  injective_edge : Function.Injective pattern.edge
  connected : pattern.arcGraph.Preconnected
  compact : IsCompact F
  weight_le : weight ≤ {e | cutEdgePoint r e ∈ F}.ncard
  markers : range pattern.edge ⊆
    (fun e : RegularCutEdge v a S =>
      (cutEdgeCell v 1 (regularCutSide v a S) e).mapSheet
        (identityCosetToCoset g) (identityCosetToCoset_equivariant g)) '' {e | cutEdgePoint r e ∈ F}

set_option maxHeartbeats 1500000 in
/-- Compactness and nesting transfer the alternating construction
from the original periodic placement to a new one. -/
theorem nonempty_positioned_oneSidedPatternOnFragment_of_preserved_nesting
    [SimplyConnectedSpace (RegularCover v)]
    (base : (baseGraph K).Preconnected) {u : V}
    (loops : ∀ t : T, ∃ p : (baseGraph K).Walk u u, walkValue v p = ev t)
    (oneEnd : Subsingleton (D).end) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (noThree : ∀ b : G, Function.Injective (fun n : ℤ => b ^ n) → ¬ ThreeRelativeEnds m b)
    (cut : FiniteCut (liftedGraph v a) S)
    {p q : CutEdge v a S → EdgePosition} {g : G} (H : AxisPoles m g)
    (i : Bool) [Infinite (V × Geometry.Schreier.Vertex (g ^ 2))]
    (common : ∀ l n : ℤ, a ^ l = (MulAut.conj g a) ^ n → a ^ l = 1)
    (preserves : ∀ (h k : G) (j l : Bool), closure (periodicCutSide p h j) ⊆ periodicCutSide p k l →
      closure (periodicCutSide q h j) ⊆ periodicCutSide q k l)
    (oldNested : ∀ n : ℤ, closure (periodicCutSide p (g ^ (n + 2))⁻¹ i) ⊆ periodicCutSide p (g ^ n)⁻¹ i)
    (oldLast : ∀ x : Cover, ∃ e o : ℤ,
      (∀ n : ℤ, x ∈ periodicCutSide p (g ^ (2 * n))⁻¹ i ↔ n ≤ e) ∧
      (∀ n : ℤ, x ∈ periodicCutSide p (g ^ (2 * n + 1))⁻¹ i ↔ n ≤ o))
    (compact : IsCompact (clippedShoreBoundary (fun n : ℤ => periodicCutSide p (g ^ n)⁻¹ i) 0)) :
    let orbit := fun n : ℤ => periodicCutSide q (g ^ n)⁻¹ i
    (∀ n, closure (orbit (n + 2)) ⊆ orbit n) ∧
      Nonempty (PositionedOneSidedPatternOnFragment (q ∘ π) g (clippedShoreBoundary orbit 0)) := by
  have previous (l n : ℤ) (eq : a ^ l = ((MulAut.conj g).symm a) ^ n) : a ^ l = 1 := by
    have moved := congrArg (MulAut.conj g : G → G) eq
    rw [map_zpow, map_zpow, (MulAut.conj g).apply_symm_apply] at moved
    apply (MulAut.conj g).injective
    rw [map_one, map_zpow, moved]
    exact common n l moved.symm
  have next (l n : ℤ) (eq : a ^ l = ((MulAut.conj g⁻¹).symm a) ^ n) : a ^ l = 1 := by
    have same : (MulAut.conj g⁻¹).symm a = MulAut.conj g a := by
      apply (MulAut.conj g⁻¹).injective
      rw [(MulAut.conj g⁻¹).apply_symm_apply]
      simp only [MulAut.conj_apply, inv_inv]
      group
    rw [same] at eq
    exact common l n eq
  obtain ⟨nested, last⟩ :=
    periodicCutSide_alternating_thresholds_of_preserved_nesting dim g i preserves oldNested oldLast
  have newCompact := isCompact_clippedShoreBoundary_periodicCutSide_of_reposition
    dim cut p q g i previous next compact
  obtain ⟨_, n, pattern, _, oneSided, injective, connected, count, markers, _⟩ :=
    exists_noncoorientable_pattern_on_clipped_positioned_cut
      base loops oneEnd dim noThree (q ∘ π) H i last newCompact
  exact ⟨nested, ⟨⟨n, pattern, oneSided, injective, connected, newCompact, count, markers⟩⟩⟩

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.nonempty_positioned_oneSidedPatternOnFragment_of_preserved_nesting

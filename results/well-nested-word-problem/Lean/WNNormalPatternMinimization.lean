import WNNormalPatternTypes
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Sequences
import Mathlib.Topology.UnitInterval

/-! The finite-type and compactness steps of minimizing the weight and
length of normal singular patterns. Lengths are given on the projected
type and its open edge coordinates. The compactification retains the
possibility that some coordinate reaches a vertex of the ambient complex. -/

namespace WellNestedWordProblem.Geometry.NormalPattern

open Filter Set
open scoped Topology

abbrev Positions (n : ℕ) := Fin n → Ioo (0 : ℝ) 1

def closePositions {n : ℕ} (p : Positions n) : Fin n → unitInterval :=
  fun i => ⟨(p i : ℝ), (p i).property.1.le, (p i).property.2.le⟩

variable {E F E' F' : Type*} {inc : E → F → Prop} {inc' : E' → F' → Prop}
variable (π : IncidenceCover inc' inc)
variable (allowed : ∀ n, NormalType inc' (Fin n) → Prop)
variable (length : ∀ n, NormalType inc (Fin n) → Positions n → ℝ)

/-- The lengths realized by the allowed normal types of a fixed weight. -/
def lengthValues (n : ℕ) : Set ℝ :=
  {r | ∃ s, allowed n s ∧ ∃ p, length n (π.project s) p = r}

structure MinimizingSequence (n : ℕ) where
  baseType : NormalType inc (Fin n)
  pattern : ℕ → NormalType inc' (Fin n)
  positions : ℕ → Positions n
  allowed_pattern : ∀ k, allowed n (pattern k)
  project_eq : ∀ k, π.project (pattern k) = baseType
  length_limit : Tendsto (fun k => length n baseType (positions k)) atTop
    (𝓝 (sInf (lengthValues π allowed length n)))
  limit : Fin n → unitInterval
  position_limit : Tendsto (fun k => closePositions (positions k)) atTop (𝓝 limit)

/-- Choose the least weight first and pass to a fixed projected type and a
convergent sequence of closed edge coordinates without changing the length infimum. -/
theorem exists_minimizingSequence [Finite E] [Finite F]
    (witness : ∃ n s, allowed n s) (bounded : ∀ n, BddBelow (lengthValues π allowed length n)) :
    ∃ n, (∀ m s, allowed m s → n ≤ m) ∧ Nonempty (MinimizingSequence π allowed length n) := by
  classical
  let n := Nat.find witness
  have least (m : ℕ) (s : NormalType inc' (Fin m)) (ok : allowed m s) : n ≤ m :=
    Nat.find_min' witness ⟨s, ok⟩
  have nonempty : (lengthValues π allowed length n).Nonempty := by
    obtain ⟨s, ok⟩ := Nat.find_spec witness
    let p : Positions n := fun _ => ⟨1/2, by norm_num, by norm_num⟩
    exact ⟨length n (π.project s) p, s, ok, p, rfl⟩
  obtain ⟨u, _, uLimit, uMem⟩ := exists_seq_tendsto_sInf nonempty (bounded n)
  have represented (k : ℕ) : ∃ s, allowed n s ∧ ∃ p, length n (π.project s) p = u k :=
    uMem k
  choose s ok p evaluate using represented
  obtain ⟨τ, indices, monotone, eq⟩ := exists_constant_projected_subsequence π s
  obtain ⟨q, _, subseq, monotone', posLimit⟩ :=
    isSeqCompact_univ (fun k => mem_univ (closePositions (p (indices k))))
  let index (k : ℕ) := indices (subseq k)
  have uLimit' := uLimit.comp (monotone.comp monotone').tendsto_atTop
  have cost : (fun k => length n τ (p (index k))) = u ∘ index := by
    funext k
    rw [← eq (subseq k)]
    exact evaluate (index k)
  exact ⟨n, least, ⟨⟨τ, s ∘ index, p ∘ index, fun k => ok (index k),
    fun k => eq (subseq k), cost ▸ uLimit', q, posLimit⟩⟩⟩

namespace MinimizingSequence

variable {π allowed length} {n : ℕ} (seq : MinimizingSequence π allowed length n)

/-- If every limiting coordinate is in the open edge, assigning the limit
coordinates to any lifted type in the sequence realizes the infimum. -/
theorem attains_infimum_of_interior
    (continuousLength : Continuous (length n seq.baseType))
    (interior : ∀ i, ((seq.limit i : unitInterval) : ℝ) ∈ Ioo 0 1) :
    ∃ p : Positions n, ∀ k,
      length n (π.project (seq.pattern k)) p = sInf (lengthValues π allowed length n) := by
  let p : Positions n := fun i => ⟨(seq.limit i : ℝ), interior i⟩
  have convergence : Tendsto seq.positions atTop (𝓝 p) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_subtype_rng.mpr
    exact (continuous_subtype_val.comp (continuous_apply i)).continuousAt.tendsto.comp seq.position_limit
  have lim := continuousLength.continuousAt.tendsto.comp convergence
  have eq : length n seq.baseType p = sInf (lengthValues π allowed length n) :=
    tendsto_nhds_unique lim seq.length_limit
  exact ⟨p, fun k => (congrArg (fun τ => length n τ p) (seq.project_eq k)).trans eq⟩

/-- The analytic step yields a least length at the chosen weight, or some
pattern vertex in the compactified limit lies at an endpoint of its edge. -/
theorem exists_minimizer_or_endpoint
    (continuousLength : Continuous (length n seq.baseType))
    (bounded : BddBelow (lengthValues π allowed length n)) :
    (∃ s p, allowed n s ∧ ∀ r q, allowed n r → length n (π.project s) p ≤ length n (π.project r) q) ∨
    ∃ i, (seq.limit i : ℝ) = 0 ∨ (seq.limit i : ℝ) = 1 := by
  by_cases interior : ∀ i, (seq.limit i : ℝ) ∈ Ioo 0 1
  · obtain ⟨p, eq⟩ := seq.attains_infimum_of_interior continuousLength interior
    refine Or.inl ⟨seq.pattern 0, p, seq.allowed_pattern 0, fun r q ok => ?_⟩
    rw [eq 0]
    exact csInf_le bounded ⟨r, ok, q, rfl⟩
  · right
    push Not at interior
    obtain ⟨i, hi⟩ := interior
    refine ⟨i, ?_⟩
    rcases eq_or_lt_of_le (seq.limit i).property.1 with zero | positive
    · exact Or.inl zero.symm
    · exact Or.inr (le_antisymm (seq.limit i).property.2 (le_of_not_gt (fun small => hi ⟨positive, small⟩)))

end MinimizingSequence

end WellNestedWordProblem.Geometry.NormalPattern

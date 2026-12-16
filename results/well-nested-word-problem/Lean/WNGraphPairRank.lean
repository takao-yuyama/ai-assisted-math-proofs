import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

namespace WellNestedWordProblem.GraphPair
variable {S I:Type} [Finite S]

/-- Nonnegative integral star multiplicities satisfying the homogeneous
gluing and admissibility equations. The rows may have either sign. -/
def solutions (balance:(S→ℕ)→+(I→ℤ)) : AddSubmonoid (S→ℕ) where
  carrier := {x | balance x=0}
  add_mem' := fun {x y} hx hy=>by change balance (x+y)=0; rw [map_add,hx,hy,add_zero]
  zero_mem' := map_zero balance

theorem solutions_fg (balance:(S→ℕ)→+(I→ℤ)) : (solutions balance).FG := by
  apply AddSubmonoid.fg_of_subtractive
  intro x hx y hxy
  change balance (x+y)=0 at hxy
  change balance x=0 at hx
  change balance y=0
  simpa [map_add,hx] using hxy

/-- The extremum is attained by an actual nonzero integral solution.
It suffices to optimize on nonzero generators of the solution monoid;
clearing the positive denominator gives an additive inequality. -/
theorem maximal_rank (balance:(S→ℕ)→+(I→ℤ)) (chi degree:(S→ℕ)→+ℚ)
    (positive:∀x∈solutions balance,x≠0 → 0<degree x) (live:∃x∈solutions balance,x≠0) :
    ∃w∈solutions balance,w≠0 ∧ ∀x∈solutions balance,x≠0 → chi x/degree x≤chi w/degree w := by
  classical
  obtain ⟨F,gen⟩ := solutions_fg balance
  have member {v:S→ℕ} (h:v∈F) : v∈solutions balance := gen ▸ AddSubmonoid.subset_closure h
  let P := F.erase 0
  have nonempty : P.Nonempty := by
    by_contra! none
    obtain ⟨x,hx,nz⟩ := live
    have small : AddSubmonoid.closure (F:Set (S→ℕ)) ≤ ⊥ := by
      apply AddSubmonoid.closure_le.mpr
      intro f hf
      apply AddSubmonoid.mem_bot.mpr
      by_contra h
      exact (Finset.notMem_empty f) (none ▸ Finset.mem_erase.mpr ⟨h,hf⟩)
    exact nz (AddSubmonoid.mem_bot.mp (small (gen.symm ▸ hx)))
  obtain ⟨w,hw,best⟩ := P.exists_max_image (fun v=>chi v/degree v) nonempty
  have wnz := (Finset.mem_erase.mp hw).1
  have win := member (Finset.mem_erase.mp hw).2
  let M := chi w/degree w
  have per (x:S→ℕ) (hx:x∈F) : chi x≤M*degree x := by
    by_cases e:x=0
    · simp [e]
    · apply (div_le_iff₀ (positive x (member hx) e)).mp
      exact best x (Finset.mem_erase.mpr ⟨e,hx⟩)
  have bound (x:S→ℕ) (hx:x∈AddSubmonoid.closure (F:Set (S→ℕ))) : chi x≤M*degree x := by
    induction hx using AddSubmonoid.closure_induction with
    | mem _ h => exact per _ h
    | zero => simp
    | add x y _ _ ix iy => simpa [map_add,mul_add] using add_le_add ix iy
  exact ⟨w,win,wnz,fun x hx h=> (div_le_iff₀ (positive x hx h)).mpr (bound x (gen.symm ▸ hx))⟩

end WellNestedWordProblem.GraphPair
#print axioms WellNestedWordProblem.GraphPair.maximal_rank

import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Defs
import Mathlib.Data.Fintype.Basic

/-! A semilinear subset of ℕ² with bounded vertical fibres satisfies one
uniform affine bound. Every period of first coordinate zero has second
coordinate zero, since all its multiples occur in the same fibre. -/
namespace WellNestedWordProblem.LinearFibers
open scoped Pointwise

def BoundedFibers (S : Set (Nat × Nat)) :=
  ∀ i, ∃ b, ∀ p ∈ S, p.1 = i → p.2 ≤ b

private theorem linear_bound {S : Set (Nat × Nat)} (hs : IsLinearSet S)
    (finite : BoundedFibers S) : ∃ C, ∀ p ∈ S, p.2 ≤ C*(p.1+1) := by
  classical
  obtain ⟨base,U,fin,rfl⟩ := hs
  let C := max base.2 (fin.toFinset.sup Prod.snd)
  have base_le : base.2 ≤ C := Nat.le_max_left _ _
  have gen (x : Nat × Nat) (hx : x ∈ U) : x.2 ≤ C*x.1 := by
    by_cases zero : x.1=0
    · obtain ⟨b,hb⟩ := finite base.1
      let p := base+(b+1) • x
      have hm : p ∈ base +ᵥ (AddSubmonoid.closure U : Set (Nat × Nat)) :=
        Set.vadd_mem_vadd_set (AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure hx) _)
      have capped := hb p hm (by simp [p,zero])
      have hi : base.2 + (b+1)*x.2 ≤ b := by simpa [p] using capped
      by_contra! pos
      have grow := Nat.mul_le_mul_left (b+1) (show 1≤x.2 by omega)
      omega
    · have hle : x.2 ≤ fin.toFinset.sup Prod.snd := Finset.le_sup (f := Prod.snd) (fin.mem_toFinset.mpr hx)
      have inc := Nat.mul_le_mul_left C (show 1≤x.1 by omega)
      have xle : x.2 ≤ C := hle.trans (Nat.le_max_right _ _)
      rw [Nat.mul_one] at inc
      exact xle.trans inc
  have all {v : Nat × Nat} (hv : v ∈ AddSubmonoid.closure U) : v.2 ≤ C*v.1 := by
    induction hv using AddSubmonoid.closure_induction with
    | mem x hx => exact gen x hx
    | zero => simp
    | add x y _ _ ih jh => simpa [Nat.mul_add] using Nat.add_le_add ih jh
  refine ⟨C,?_⟩
  intro p hp
  obtain ⟨v,hv,rfl⟩ := Set.mem_vadd_set.mp hp
  have inc := all hv
  change base.2+v.2 ≤ C*(base.1+v.1+1)
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one]
  omega

theorem bound {S : Set (Nat × Nat)} (hs : IsSemilinearSet S) (finite : BoundedFibers S) :
    ∃ C, ∀ p ∈ S, p.2 ≤ C*(p.1+1) := by
  classical
  obtain ⟨parts,fin,pieces,rfl⟩ := hs
  have each (s : parts) : ∃ C, ∀ p ∈ s.val, p.2 ≤ C*(p.1+1) := by
    apply linear_bound (pieces s _)
    · intro i
      obtain ⟨b,hb⟩ := finite i
      exact ⟨b,fun p hp => hb p (Set.mem_sUnion_of_mem hp s.property)⟩
    · exact s.property
  choose c hc using each
  let _ := fin.fintype
  refine ⟨Finset.univ.sup c,?_⟩
  rintro p ⟨s,hs,hp⟩
  exact (hc ⟨s,hs⟩ p hp).trans (Nat.mul_le_mul_right _ (Finset.le_sup (f := c) (Finset.mem_univ _)))

#print axioms bound
end WellNestedWordProblem.LinearFibers

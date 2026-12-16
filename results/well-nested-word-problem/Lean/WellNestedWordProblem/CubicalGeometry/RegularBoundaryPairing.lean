import WellNestedWordProblem.MalnormalSpecialQuotients.RegularSheetActions
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! At a gluing stage every finite cover can be repeated until
all pieces have the same degree. Matched regular boundary
actions can then be glued by an equivariant free involution. -/
namespace WellNestedWordProblem.CubicalGeometry.Gluing

open scoped BigOperators
open WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

theorem common_positive_cover_degree {P : Type} [Fintype P] (degree : P→ℕ)
    (positive : ∀ p,0<degree p) :
    ∃ d : ℕ,0<d ∧ ∃ copies : P→ℕ,
      ∀ p,0<copies p ∧ copies p*degree p=d := by
  classical
  let d := ∏ p,degree p
  have pos : 0<d := Finset.prod_pos (fun p _=>positive p)
  have divides (p : P) : degree p ∣ d := Finset.dvd_prod_of_mem degree (Finset.mem_univ p)
  refine ⟨d,pos,fun p=>d/degree p,?_⟩
  intro p
  have read : (d/degree p)*degree p=d := Nat.div_mul_cancel (divides p)
  refine ⟨?_,read⟩
  apply Nat.pos_of_ne_zero
  intro empty
  change d/degree p=0 at empty
  rw [empty,zero_mul] at read
  exact pos.ne' read.symm

variable {G X Y : Type} [Group G]

/-- The same sheet identification is used in reverse on the
second boundary, so the gluing is involutive without fixed points. -/
def pairedBoundaryInvolution (e : X≃Y) : Equiv.Perm (X⊕Y) where
  toFun := Sum.elim (Sum.inr ∘ e) (Sum.inl ∘ e.symm)
  invFun := Sum.elim (Sum.inr ∘ e) (Sum.inl ∘ e.symm)
  left_inv := by rintro (x|y) <;> simp
  right_inv := by rintro (x|y) <;> simp

theorem paired_boundary_involution_sq (e : X≃Y) :
    pairedBoundaryInvolution e*pairedBoundaryInvolution e=1 := by
  ext x
  exact (pairedBoundaryInvolution e).left_inv x

theorem paired_boundary_involution_moves (e : X≃Y) (x : X⊕Y) :
    pairedBoundaryInvolution e x≠x := by
  cases x <;> simp [pairedBoundaryInvolution]

def boundarySumMap (ρ : G→*Equiv.Perm X) (σ : G→*Equiv.Perm Y) :
    G→*Equiv.Perm (X⊕Y) where
  toFun g := Equiv.sumCongr (ρ g) (σ g)
  map_one' := by rw [map_one,map_one]; ext a; cases a <;> rfl
  map_mul' g h := by rw [map_mul,map_mul]; ext a; cases a <;> rfl

theorem paired_boundary_equivariant (ρ : G→*Equiv.Perm X) (σ : G→*Equiv.Perm Y)
    (e : X≃Y) (agree : ∀ g x,e (ρ g x)=σ g (e x)) :
    ∀ g,Commute (pairedBoundaryInvolution e) (boundarySumMap ρ σ g) := by
  intro g
  apply Equiv.ext
  rintro (x|y)
  · exact congrArg Sum.inr (agree g x)
  · apply congrArg Sum.inl
    apply e.injective
    rw [e.apply_symm_apply,agree,e.apply_symm_apply]

theorem regular_boundary_involution [Finite X] [Finite Y]
    (ρ : G→*Equiv.Perm X) (σ : G→*Equiv.Perm Y) (same : ρ.ker=σ.ker)
    (regularL : ∀ g x,ρ g x=x → ρ g=1) (regularR : ∀ g x,σ g x=x → σ g=1)
    (degrees : Nat.card X=Nat.card Y) :
    ∃ τ : Equiv.Perm (X⊕Y),τ*τ=1 ∧ (∀ x,τ x≠x) ∧
      (∀ x,∃ y,τ (Sum.inl x)=Sum.inr y) ∧ (∀ g,Commute τ (boundarySumMap ρ σ g)) := by
  obtain ⟨e,agree⟩ := regular_actions_intertwine ρ σ same regularL regularR degrees
  exact ⟨pairedBoundaryInvolution e,paired_boundary_involution_sq e,paired_boundary_involution_moves e,
    fun x=>⟨e x,rfl⟩,paired_boundary_equivariant ρ σ e agree⟩

end WellNestedWordProblem.CubicalGeometry.Gluing

#print axioms WellNestedWordProblem.CubicalGeometry.Gluing.regular_boundary_involution

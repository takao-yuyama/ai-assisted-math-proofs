import WNExchangeIndependentField
import WNExchangeFieldModel

/-! The pre-row, row and post-row independent block laws give exactly the
two fields used by the grammar, including independence of both components
of every selected auxiliary pair. -/
namespace WellNestedWordProblem.Exchange.RoleLaw
open WellNestedWordProblem.Exchange.Box WellNestedWordProblem.Exchange.IndependentField
variable {A C X : Type} [Fintype A] [Fintype C] [Fintype X] [DecidableEq A] [DecidableEq C]

abbrev Role (A C : Type) := A ⊕ (C ⊕ A)

def joint (cols : C→X) (nodes : A→X×X) : Role A C→X
  | .inl p => (nodes p).1
  | .inr (.inl c) => cols c
  | .inr (.inr p) => (nodes p).2

def split : (Role A C→X) ≃ ((C→X)×(A→X×X)) where
  toFun w := (fun c => w (.inr (.inl c)), fun p => (w (.inl p),w (.inr (.inr p))))
  invFun w := joint w.1 w.2
  left_inv w := by funext k; cases k with | inl p => rfl | inr q => cases q <;> rfl
  right_inv w := by cases w; rfl

def columns (p : Role A C→Law X) (c : C) := p (.inr (.inl c))
noncomputable def nodes (p : Role A C→Law X) (a : A) := (p (.inl a)).prod (p (.inr (.inr a)))

theorem weight (p : Role A C→Law X) (w : Role A C→X) :
    (pi p).atom w=((pi (columns p)).prod (pi (nodes p))).atom (split w) := by
  simp [pi,split,columns,nodes,Law.prod,Fintype.prod_sum_type,Finset.prod_mul_distrib,mul_assoc,mul_left_comm,mul_comm]

theorem mean (p : Role A C→Law X) (f : (Role A C→X)→ℝ) :
    (pi p).avg f=(pi (columns p)).avg (fun c => (pi (nodes p)).avg (fun v => f (joint c v))) := by
  let q := (pi (columns p)).prod (pi (nodes p))
  change _=(pi (columns p)).avg (fun c => (pi (nodes p)).avg (fun v => (fun cv => f (split.symm cv)) (c,v)))
  rw [←avg_prod (pi (columns p)) (pi (nodes p)) (fun cv => f (split.symm cv))]
  change (∑w,(pi p).atom w*f w)=∑t,q.atom t*f (split.symm t)
  apply Fintype.sum_equiv split
  intro w; rw [weight,Equiv.symm_apply_apply]

def sequence (as : List A) (cs : List C) : List (Role A C) :=
  as.map Sum.inl ++ cs.map (fun c => .inr (.inl c)) ++ as.map (fun a => .inr (.inr a))

omit [Fintype A] [Fintype C] [DecidableEq A] [DecidableEq C] in
theorem covers (as : List A) (cs : List C) (allA : ∀a,a∈as) (allC : ∀c,c∈cs) (j : Role A C) : j∈sequence as cs := by
  cases j with
  | inl a => simp [sequence,allA]
  | inr j => cases j with | inl c => simp [sequence,allC] | inr a => simp [sequence,allA]

omit [Fintype A] [Fintype C] [DecidableEq A] [DecidableEq C] in
theorem distinct (as : List A) (cs : List C) (a : as.Nodup) (c : cs.Nodup) : (sequence as cs).Nodup := by
  simp only [sequence,List.nodup_append]
  refine ⟨⟨a.map Sum.inl_injective,c.map (fun _ _ h => Sum.inl.inj (Sum.inr.inj h)),?_⟩,
    a.map (fun _ _ h => Sum.inr.inj (Sum.inr.inj h)),?_⟩
  · intro x hx y hy eq
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    cases eq
  · intro x hx y hy eq
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    rcases List.mem_append.mp hx with h|h <;> obtain ⟨_,_,rfl⟩ := List.mem_map.mp h <;> cases eq

#print axioms mean
#print axioms distinct
end WellNestedWordProblem.Exchange.RoleLaw

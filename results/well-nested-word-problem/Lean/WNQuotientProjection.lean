import WNExchangeUniformProducts
import WNExchangePairLaw

/-! A simultaneous record for independently repeated rows has a heavy
one-coordinate projection after all unselected rows are frozen. Its
probability exponent depends only on the reciprocal density of the
selected rows, not on the number of repetitions. -/
namespace WellNestedWordProblem.Quotient.Projection
open WellNestedWordProblem.Exchange.Box WellNestedWordProblem.Exchange.Atoms WellNestedWordProblem.Exchange.Probability WellNestedWordProblem.Exchange.IndependentField WellNestedWordProblem.Exchange.UniformProducts
variable {J X : Type} [Fintype J] [DecidableEq J] [Fintype X]

theorem rectangle (w : J→Law X) (P : J→X→Prop) :
    chance (pi w) (fun z => ∀j,P j (z j))=∏j,chance (w j) (P j) := by
  classical
  unfold chance Law.avg mean
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro z _
  by_cases yes : ∀j,P j (z j)
  · simp [yes,pi]
  · obtain ⟨j,no⟩ := not_forall.mp yes
    simp only [yes,ite_false,mul_zero]
    symm; apply Finset.prod_eq_zero (Finset.mem_univ j); simp [no]

theorem separate (w : J→Law X) (S : Finset J) (f : (J→X)→ℝ) :
    (pi w).avg f=(pi (fun j : {i // i∉S} => w j)).avg (fun outside =>
      (pi (fun j : {i // i∈S} => w j)).avg (fun inside =>
        f ((Equiv.piEquivPiSubtypeProd (fun i => i∈S) (fun _ => X)).symm (inside,outside)))) := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (fun i => i∈S) (fun _ => X)
  let a := pi (fun j : {i // i∈S} => w j)
  let b := pi (fun j : {i // i∉S} => w j)
  have weights (z : J→X) : (pi w).atom z=(a.prod b).atom (e z) :=
    by
      have raw := (Fintype.prod_subtype_mul_prod_subtype (fun i => i∈S) (fun i => (w i).atom (z i))).symm
      rw [show Subtype.fintype (fun i => i∈S)=Finset.Subtype.fintype S from Subsingleton.elim ..] at raw
      exact raw
  change _=b.avg (fun out => a.avg (fun inside => f (e.symm (inside,out))))
  rw [WellNestedWordProblem.Exchange.PairLaw.avg_swap b a,←avg_prod a b (fun v => f (e.symm v))]
  change (∑ z,(pi w).atom z*f z)=∑ t,(a.prod b).atom t*f (e.symm t)
  exact Fintype.sum_equiv e _ _ (fun z => by simp [weights])

noncomputable def shadow (E : (J→X)→Prop) (i : J) (x : X) := ∃field,E field ∧ field i=x

theorem coordinate [Nonempty J] (w : J→Law X) (E : (J→X)→Prop) (a : ℝ) (n c : Nat)
    (na : 0≤a) (unit : a≤1) (len : n≤c*Fintype.card J) (prob : a^n≤chance (pi w) E) :
    ∃i,a^c≤chance (w i) (shadow E i) := by
  classical
  obtain ⟨j,_,maximal⟩ := Finset.exists_max_image Finset.univ (fun j => chance (w j) (shadow E j)) Finset.univ_nonempty
  have contained := chance_mono (pi w) (E:=E) (F:=fun z => ∀i,shadow E i (z i)) (fun z hz i => ⟨z,hz,rfl⟩)
  rw [rectangle] at contained
  have upper := Finset.prod_le_prod₀ (f:=fun i => chance (w i) (shadow E i)) (s:=Finset.univ) (fun i _ => avg_pos (w i) (fun _ => by split <;> norm_num))
    (fun i hi => maximal i hi)
  simp only [Finset.prod_const,Finset.card_univ] at upper
  refine ⟨j,le_of_pow_le_pow_left₀ (Fintype.card_ne_zero (α:=J)) (avg_pos _ (fun _ => by split <;> norm_num)) ?_⟩
  rw [←pow_mul]
  exact (pow_le_pow_of_le_one na unit len).trans (prob.trans (contained.trans upper))

theorem project (w : J→Law X) (S : Finset J) (has : S.Nonempty) (E : (J→X)→Prop)
    (a : ℝ) (n c : Nat) (na : 0≤a) (unit : a≤1) (len : n≤c*S.card) (prob : a^n≤chance (pi w) E) :
    ∃ (outside : {j // j∉S}→X) (i : S) (P : X→Prop), a^c≤chance (w i) P ∧
      ∀x,P x → ∃z : J→X,E z ∧ z i=x ∧ ∀ j : {i // i∉S},z j=outside j := by
  classical
  let _ : Nonempty S := has.to_subtype
  have domain : Nonempty X := by
    by_contra! empty
    let y := w (Classical.choice (inferInstance : Nonempty S)).val
    have h : (∑i:X,y.atom i)=0 := Finset.sum_eq_zero (fun x _ => isEmptyElim x)
    linarith [y.total]
  let _ : Nonempty X := domain
  let e := Equiv.piEquivPiSubtypeProd (fun i => i∈S) (fun _ => X)
  let local_ (out : {j // j∉S}→X) (inside : S→X) := E (e.symm (inside,out))
  let m (out : {j // j∉S}→X) := chance (pi (fun j : S => w j)) (local_ out)
  obtain ⟨out,_,mx⟩ := Finset.exists_max_image Finset.univ m Finset.univ_nonempty
  have cut : chance (pi w) E≤m out := by
    unfold chance
    rw [separate w S]
    exact chance_bound _ _ (fun z => mx z (Finset.mem_univ z))
  obtain ⟨i,bound⟩ := coordinate (fun j : S => w j) (local_ out) a n c na unit (by simpa using len) (prob.trans cut)
  refine ⟨out,i,shadow (local_ out) i,bound,?_⟩
  intro x hx
  obtain ⟨inner,yes,eq⟩ := hx
  refine ⟨e.symm (inner,out),yes,?_,?_⟩
  · simpa [e,Equiv.piEquivPiSubtypeProd,i.property] using eq
  · intro j; simp [e,Equiv.piEquivPiSubtypeProd,j.property]

#print axioms project
end WellNestedWordProblem.Quotient.Projection

import WNQuotientProjection

/-! A good region at a row may meet a bounded number of other rows,
even when an individual row is met by many regions. Isolating vertices
by independent bits gives a set of rows whose regions can be exchanged
after every other row has been frozen. -/
namespace WellNestedWordProblem.Quotient.IndependentRows
open WellNestedWordProblem.Quotient.Projection WellNestedWordProblem.Exchange.Box WellNestedWordProblem.Exchange.Probability WellNestedWordProblem.Exchange.Atoms
  WellNestedWordProblem.Exchange.UniformProducts WellNestedWordProblem.Exchange.IndependentField
variable {J : Type} [Fintype J] [DecidableEq J]

private def constraint (near : J→Finset J) (i j : J) (b : Bool) : Prop :=
  j∈insert i (near i) → b=decide (i=j)

private noncomputable def chosen (near : J→Finset J) (bits : J→Bool) : Finset J := by
  classical exact Finset.univ.filter (fun i => ∀j,constraint near i j (bits j))

omit [Fintype J] in
private theorem chance_coordinate (near : J→Finset J) (i j : J) :
    chance (uniform Bool) (constraint near i j) =
      if j∈insert i (near i) then (2:ℝ)⁻¹ else 1 := by
  classical
  by_cases mem : j∈insert i (near i) <;> by_cases eq : i=j <;>
    norm_num [chance,uniform,Law.avg,mean,constraint,mem,eq,Fintype.sum_bool]

private theorem survive (near : J→Finset J) (i : J) (no : i∉near i) :
    chance (pi (fun _ : J => uniform Bool)) (fun z => i∈chosen near z)=(2:ℝ)⁻¹^((near i).card+1) := by
  classical
  simp only [chosen,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [rectangle]
  simp only [chance_coordinate]
  rw [Finset.prod_ite]
  simp only [Finset.prod_const,one_pow,mul_one]
  rw [show Finset.univ.filter (fun j => j∈insert i (near i))=insert i (near i) by ext; simp, Finset.card_insert_of_notMem no]

theorem select (near : J→Finset J) (D : Nat) (no : ∀i,i∉near i) (bound : ∀i,(near i).card≤D) :
    ∃ S : Finset J,Fintype.card J≤2^(D+1)*S.card ∧ ∀i∈S,Disjoint (near i) S := by
  classical
  let w := pi (fun _ : J => uniform Bool)
  let c := (2:ℝ)⁻¹^(D+1)
  have low (i : J) : c≤chance w (fun z => i∈chosen near z) := by
    rw [show w=pi (fun _ : J => uniform Bool) from rfl,survive _ _ (no i)]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_succ (bound i))
  obtain ⟨best,_,mx⟩ := Finset.exists_max_image Finset.univ (fun z : J→Bool => (chosen near z).card) Finset.univ_nonempty
  have expected : (∑i,chance w (fun z => i∈chosen near z))=w.avg (fun z => ((chosen near z).card:ℝ)) := by
    simp only [chance,Law.avg,mean]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    rw [←Finset.mul_sum]
    congr 1
    trans ∑ _i ∈ (Finset.univ.filter (fun i => i∈chosen near z)),(1:ℝ)
    · rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases mem : i∈chosen near z <;> simp [mem]
    · simp
  have hi : w.avg (fun z => ((chosen near z).card:ℝ))≤(chosen near best).card :=
    chance_bound _ _ (fun z => by exact_mod_cast mx z (Finset.mem_univ z))
  have lower := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => low i)
  rw [expected] at lower
  have total := lower.trans hi
  simp [c,inv_pow] at total
  refine ⟨chosen near best,?_,?_⟩
  · have H : (Fintype.card J:ℝ)≤((chosen near best).card:ℝ)*2^(D+1) := by
      exact (div_le_iff₀ (by positivity : 0<(2:ℝ)^(D+1))).mp (by simpa [div_eq_mul_inv] using total)
    exact_mod_cast (by simpa [mul_comm] using H : (Fintype.card J:ℝ)≤2^(D+1)*((chosen near best).card:ℝ))
  · intro i hi
    apply Finset.disjoint_left.mpr
    intro j mem hj
    have ei := (Finset.mem_filter.mp hi).2 j (Finset.mem_insert_of_mem mem)
    have ej := (Finset.mem_filter.mp hj).2 j (Finset.mem_insert_self j _)
    have different : i≠j := by rintro rfl; exact no i mem
    simp [different] at ei
    simp at ej
    simp_all

#print axioms select
end WellNestedWordProblem.Quotient.IndependentRows

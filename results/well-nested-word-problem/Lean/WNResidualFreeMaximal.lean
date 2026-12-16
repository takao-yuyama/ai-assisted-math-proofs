import WNResidualFreeRefine
import WNResidualFreeBound
import WNPlaneFreeFactors

namespace WellNestedWordProblem.ResidualFreeFactors
variable {G:Type} [Group G]

/-- There is no finite free product expression with two or more
nontrivial factors. In particular this rules out a binary free splitting. -/
def Indecomposable (G:Type) [Group G] : Prop := ∀d:Factorization G,Fintype.card d.I ≤ 1

theorem indecomposable_factors [Group.ResiduallyFinite G] [Group.FG G] [Nontrivial G] :
    ∃d:Factorization G,∀i,Group.FG (d.F i) ∧ Indecomposable (d.F i) := by
  classical
  obtain ⟨s,gen,fin⟩ := Group.fg_iff.mp (inferInstance:Group.FG G)
  let sizes : Set Nat := {n | ∃d:Factorization G,Fintype.card d.I = n}
  have bdd : BddAbove sizes := by
    refine ⟨2*fin.toFinset.card,?_⟩
    rintro n ⟨d,rfl⟩
    exact residual_bound d.F d.iso fin.toFinset (by simpa using gen)
  have inhabited : sizes.Nonempty := ⟨_,Factorization.single G,rfl⟩
  obtain ⟨d,hd⟩ := Nat.sSup_mem inhabited bdd
  let _ : Group.FG (Monoid.CoprodI d.F) :=
    Group.fg_of_surjective (f:=d.iso.symm.toMonoidHom) d.iso.symm.surjective
  refine ⟨d,fun i=>⟨WNPlane.FreeFactors.factor_fg _ _,?_⟩⟩
  intro b
  by_contra! many
  let k (j:d.I) : Factorization (d.F j) := if eq:i=j then eq ▸ b else Factorization.single _
  have one (j:d.I) : 1 ≤ Fintype.card (k j).I := by
    by_cases eq:i=j
    · subst j
      simpa [k] using many.le
    · simp [k,eq,Factorization.single]
  have more : 1 < Fintype.card (k i).I := by simpa [k] using many
  have larger : Fintype.card d.I < Fintype.card (d.refine k).I := by
    rw [Factorization.card_refine]
    simpa using Finset.sum_lt_sum (s:=Finset.univ) (f:=fun _=>1)
      (g:=fun j=>Fintype.card (k j).I) (fun j _=>one j) ⟨i,Finset.mem_univ _,more⟩
  have upper : Fintype.card (d.refine k).I ≤ sSup sizes :=
    le_csSup bdd (show Fintype.card (d.refine k).I ∈ sizes from ⟨d.refine k,rfl⟩)
  omega

end WellNestedWordProblem.ResidualFreeFactors
#print axioms WellNestedWordProblem.ResidualFreeFactors.indecomposable_factors

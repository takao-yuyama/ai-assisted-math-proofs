import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleCosets

/-! Finite-index passage for the finite-cover consequence of MSQT.
The hypotheses involve one induced peripheral for each double
coset. The original thresholds are fixed before choosing the normal
peripherally finite filling. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Cover
open WellNestedWordProblem.CubicalGeometry.Depth
variable {G I:Type} [Group G] (B:Subgroup G) [B.Normal] (P:I→Subgroup G)

def FillingCovers {A J:Type} [Group A] (D:J→Subgroup A) : Prop :=
  ∃T:(j:J)→FiniteIndexNormalSubgroup (D j),∀N:(j:J)→Subgroup (D j),
    (∀j,(N j).Normal) → (∀j,(N j).FiniteIndex) → (∀j,N j≤(T j).toSubgroup) →
    FiniteTorsionCovers (A⧸Subgroup.normalClosure (raw D N))

theorem finite_extension [B.FiniteIndex]
    (cover:FillingCovers (fun j:Label B P=>peripheral B P j.1 j.2.out)) : FillingCovers P := by
  classical
  obtain ⟨U,good⟩:=cover
  let _ (i:I) : Finite (Classes B P i):=Quotient.finite _
  let V (i:I) (q:Classes B P i):= (U ⟨i,q⟩).toSubgroup
  let _ (i:I) (q:Classes B P i) : (V i q).FiniteIndex:=(U ⟨i,q⟩).isFiniteIndex'
  obtain ⟨T,small,restrict⟩:=selected_threshold B P (Classes B P) (fun _ q=>q.out) V
  refine ⟨T,?_⟩
  intro N normal finite_ chosen
  have intoB (i:I):N i≤domain B P i := (chosen i).trans (small i)
  have under : raw P N⊆B := by rintro _ ⟨i,n,rfl⟩; exact intoB i n.property
  apply transfer B (raw P N) under
  let e:=QuotientGroup.quotientMulEquivOfEq (reduced_closure B P N normal intoB)
  apply FiniteTorsionCovers.pullback e.toMonoidHom e.injective
  let M (j:Label B P):=localKernel B P N j.1 j.2.out
  exact good M (fun j=>local_normal B P N normal j.1 j.2.out)
    (fun j=>local_finite_index B P N finite_ j.1 j.2.out)
    (fun j=>restrict N chosen j.1 j.2)

#print axioms finite_extension
end WellNestedWordProblem.MalnormalSpecialQuotients.Cover


import WNResidualFreeRank

namespace WellNestedWordProblem.ResidualFreeFactors
variable {G I:Type} [Group G] [Group.ResiduallyFinite G] [Fintype I]
variable (F:I→Type) [∀i,Group (F i)] [∀i,Nontrivial (F i)]

/-- A single finite product of finite quotients detects a chosen
nonidentity element from each of the finitely many factors. -/
theorem residual_bound (e:Monoid.CoprodI F ≃* G) (s:Finset G)
    (gen:Subgroup.closure (s:Set G) = ⊤) : Fintype.card I ≤ 2*s.card := by
  classical
  choose x hx using (fun i:I=>exists_ne (1:F i))
  let embed (i:I) : F i→*G := e.toMonoidHom.comp Monoid.CoprodI.of
  have nonzero (i:I) : embed i (x i) ≠ 1 := fun eq=>hx i
    ((e.injective.comp (Monoid.CoprodI.of_injective (M:=F) i)) (eq.trans (map_one (embed i)).symm))
  choose H exclude using (fun i=>Group.exists_finiteIndexNormalSubgroup_notMem (embed i (x i)) (nonzero i))
  let Q := (i:I)→ G ⧸ (H i).toSubgroup
  let test : G→*Q := MonoidHom.pi (fun i=>QuotientGroup.mk' (H i).toSubgroup)
  let f (i:I) := test.comp (embed i)
  have detect (i:I) : ∃y:F i,f i y ≠ 1 := by
    refine ⟨x i,fun h=>exclude i ?_⟩
    exact (QuotientGroup.eq_one_iff _).mp (congrFun h i)
  let pre := s.map e.symm.toEquiv.toEmbedding
  have generates : Subgroup.closure (↑pre:Set (Monoid.CoprodI F)) = ⊤ := by
    dsimp only [pre]
    rw [Finset.coe_map]
    change Subgroup.closure (e.symm.toMonoidHom '' (s:Set G)) = ⊤
    rw [← MonoidHom.map_closure,gen,Subgroup.map_top_of_surjective _ e.symm.surjective]
  simpa [pre] using number_of_factors f detect pre generates

end WellNestedWordProblem.ResidualFreeFactors
#print axioms WellNestedWordProblem.ResidualFreeFactors.residual_bound

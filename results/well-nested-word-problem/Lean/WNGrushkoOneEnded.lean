import GrushkoRank.RankAdditivity
import WNMinimalRankSubgroup

namespace WellNestedWordProblem.Classification
open WNPlane WellNestedWordProblem.ResidualFreeFactors
attribute [local instance] WNPlane.projectInstance

theorem factor_rank_descent (J:Type) [Group J] [Group.FG J] (d:Factorization J)
    (many:1<Fintype.card d.I) (i:d.I) : @Group.rank (d.F i) _ (fg_factor d i) < Group.rank J := by
  classical
  let _ : Nontrivial d.I := Fintype.one_lt_card_iff_nontrivial.mp many
  obtain ⟨j,ne⟩ := exists_ne i
  obtain ⟨π,onto⟩ := d.onto_pair ne.symm
  let _ := fg_factor d i
  let _ := fg_factor d j
  have bound := Group.rank_le_of_surjective π onto
  rw [MarshallHall.GeneralGrushko.rank_coprod_eq_add] at bound
  have pos := Group.rank_pos (d.F j)
  omega

variable {G:Type} [Group G] [Group.FG G]

/-- No residual finiteness of any of the groups is required. -/
theorem torsionfree_one_ended (wp:HasWellNestedWordProblem G) (tf:∀x:G,IsOfFinOrder x→x=1)
    (bad:¬∃H:Subgroup G,H.FiniteIndex∧IsFreeGroup H) :
    ∃(J:Type) (_:Group J) (e:J→*G),Function.Injective e∧Group.FG J∧Infinite J∧
      HasWellNestedWordProblem J∧(∀x:J,IsOfFinOrder x→x=1)∧(¬∃H:Subgroup J,H.FiniteIndex∧IsFreeGroup H)∧
      ∀{T:Type} {v:T→J},MullerSchupp.CenterGeometry.Marking v→WellNestedWordProblem.Geometry.RayBoundary.OneEnded v :=
  one_ended_of_rank_descent wp tf bad factor_rank_descent

/-- A finite-index torsion-free subgroup suffices even if one only knows
how to separate torsion by finite quotients of the ambient group. -/
theorem finite_index_one_ended (N:Subgroup G) [N.FiniteIndex]
    (nt:∀x∈N,IsOfFinOrder x→x=1) (wp:HasWellNestedWordProblem G)
    (bad:¬∃H:Subgroup G,H.FiniteIndex∧IsFreeGroup H) :
    ∃(J:Type) (_:Group J) (e:J→*G),Function.Injective e∧Group.FG J∧Infinite J∧
      HasWellNestedWordProblem J∧(∀x:J,IsOfFinOrder x→x=1)∧(¬∃H:Subgroup J,H.FiniteIndex∧IsFreeGroup H)∧
      ∀{T:Type} {v:T→J},MullerSchupp.CenterGeometry.Marking v→WellNestedWordProblem.Geometry.RayBoundary.OneEnded v := by
  have tf (x:N) (ord:IsOfFinOrder x) : x=1 := by
    apply Subtype.ext
    obtain ⟨n,pos,eq⟩ := ord.exists_pow_eq_one
    exact nt x x.property (isOfFinOrder_iff_pow_eq_one.mpr ⟨n,pos,congrArg Subtype.val eq⟩)
  have nvf : ¬∃H:Subgroup N,H.FiniteIndex∧IsFreeGroup H := by
    intro vf
    exact bad ((WellNestedWordProblem.FreeIndex.isVirtuallyFree_iff_exists_finiteIndex_and_isFreeGroup G).mp (finite_index_extension N ((WellNestedWordProblem.FreeIndex.isVirtuallyFree_iff_exists_finiteIndex_and_isFreeGroup N).mpr vf)))
  obtain ⟨J,grp,e,inj,fg,infJ,lang,tors,nfree,ends⟩ := torsionfree_one_ended
    (word_problem_of_embedding wp N.subtype N.subtype_injective) tf nvf
  exact ⟨J,grp,N.subtype.comp e,N.subtype_injective.comp inj,fg,infJ,lang,tors,nfree,ends⟩

end WellNestedWordProblem.Classification
#print axioms WellNestedWordProblem.Classification.factor_rank_descent
#print axioms WellNestedWordProblem.Classification.finite_index_one_ended

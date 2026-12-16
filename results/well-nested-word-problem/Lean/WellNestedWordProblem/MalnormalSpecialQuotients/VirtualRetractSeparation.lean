import WellNestedWordProblem.MalnormalSpecialQuotients.CanonicalRetraction
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinFiniteCosets

/-! Virtual retracts are separable in a residually finite group.
For elements in the retracting subgroup, compare the two maps to
one finite quotient, before and after retraction. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients
variable {G:Type} [Group G]

def Separates (H:Subgroup G) : Prop :=
  ∀g∉H,∃K:Subgroup G,K.FiniteIndex ∧ H≤K ∧ g∉K

theorem separates_finite (H:Subgroup G) (closed:Separates H) (bad:Finset G) (outside:∀g∈bad,g∉H) :
    ∃K:Subgroup G,K.FiniteIndex ∧ H≤K ∧ ∀g∈bad,g∉K := by
  classical
  induction bad using Finset.induction_on with
  | empty => exact ⟨⊤,inferInstance,le_top,by simp⟩
  | insert x s _ ih =>
    obtain ⟨K,_,inc,miss⟩:=ih (fun a ha=>outside a (Finset.mem_insert_of_mem ha))
    obtain ⟨J,_,inc',avoid⟩:=closed x (outside x (Finset.mem_insert_self ..))
    refine ⟨K⊓J,inferInstance,le_inf inc inc',?_⟩
    intro g hg mem
    rcases Finset.mem_insert.mp hg with rfl|inS
    · exact avoid mem.2
    · exact miss g inS mem.1

theorem virtual_retract_separates [Group.ResiduallyFinite G] (H K:Subgroup G) [K.FiniteIndex]
    (inc:H≤K) (r:K→*H) (fixed:∀g:H,r (Subgroup.inclusion inc g)=g) : Separates H := by
  intro g outside
  by_cases kg:g∈K
  · let x:K:=⟨g,kg⟩
    have ne:g≠(r x).val:=fun eq=>outside (eq ▸ (r x).property)
    obtain ⟨N,miss⟩:=Group.exists_finiteIndexNormalSubgroup_of_residuallyFinite g (r x).val ne
    let Q:=G⧸N.toSubgroup
    let π:=QuotientGroup.mk' N.toSubgroup
    let f:K→*Q×Q:=(π.comp K.subtype).prod (π.comp (H.subtype.comp r))
    let V:=(Artin.diagonal Q).comap f
    let W:=V.map K.subtype
    let _ : V.FiniteIndex:=inferInstanceAs ((Artin.diagonal Q).comap f).FiniteIndex
    have idx : W.FiniteIndex:=⟨by
      rw [show W=V.map K.subtype from rfl,Subgroup.index_map_subtype]
      exact Nat.mul_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H:=V)) (Subgroup.FiniteIndex.index_ne_zero (H:=K))⟩
    refine ⟨W,idx,?_,?_⟩
    · intro h hh
      let z:H:=⟨h,hh⟩
      refine ⟨Subgroup.inclusion inc z,?_,rfl⟩
      exact congrArg (fun u:H=>π u.val) (fixed z).symm
    · rintro ⟨z,hz,eq⟩
      have same:z=x:=Subtype.ext eq
      exact miss (show π x.val=π (r x).val from same ▸ hz)
  · exact ⟨K,inferInstance,inc,kg⟩

end WellNestedWordProblem.MalnormalSpecialQuotients


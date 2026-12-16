import WellNestedWordProblem.MalnormalSpecialQuotients.CanonicalRetraction
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinFiniteCosets

/-! A finite normal deck-group cover can be refined by a voltage
cover induced from a finite Artin-group quotient. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

/-- The pullback of a finite quotient under a virtual retraction
restricts to the original quotient. Its normal core gives an
ambient finite quotient that refines the same kernel. -/
theorem ambient_normal_refinement_of_virtual_retract {G : Type} [Group G]
    (H K : Subgroup G) [K.FiniteIndex] (inc : H≤K)
    (r : K→*H) (fixed : ∀ h : H, r (Subgroup.inclusion inc h)=h)
    (deck : FiniteIndexNormalSubgroup H) (given : FiniteIndexNormalSubgroup G) :
    ∃ N : FiniteIndexNormalSubgroup G, N.toSubgroup≤given.toSubgroup ∧
      N.toSubgroup.comap H.subtype ≤ deck.toSubgroup := by
  let q := QuotientGroup.mk' deck.toSubgroup
  let f := q.comp r
  let D := f.ker.map K.subtype
  let _ : f.ker.FiniteIndex := inferInstance
  let _ : D.FiniteIndex := ⟨by
    change (f.ker.map K.subtype).index≠0
    rw [Subgroup.index_map_subtype]
    exact Nat.mul_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := f.ker))
      (Subgroup.FiniteIndex.index_ne_zero (H := K))⟩
  let N := given⊓FiniteIndexNormalSubgroup.ofSubgroup D.normalCore
  refine ⟨N,fun _ h => h.1,?_⟩
  intro h hh
  have inD : h.val∈D := D.normalCore_le hh.2
  obtain ⟨z,hz,read⟩ := inD
  have zEq : z=Subgroup.inclusion inc h := Subtype.ext read
  have qh : q h=1 := by
    change q (r z)=1 at hz
    rwa [zEq,fixed h] at hz
  exact (QuotientGroup.eq_one_iff h).mp qh

namespace ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

theorem artin_cover_refines_finite_deck_cover {L V : Type} [Finite V] {E : L → L → Prop}
    (X : Local E V) (o : V) (deck : FiniteIndexNormalSubgroup (loops X o))
    (given : FiniteIndexNormalSubgroup (Artin E)) :
    ∃ N : FiniteIndexNormalSubgroup (Artin E), N.toSubgroup≤given.toSubgroup ∧
      N.toSubgroup.comap (loops X o).subtype ≤ deck.toSubgroup := by
  obtain ⟨K,idx,inc,r,fixed⟩ := virtual_retract X o
  let _ : K.FiniteIndex := idx
  exact ambient_normal_refinement_of_virtual_retract (loops X o) K inc r fixed deck given

end ArtinWall
end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.artin_cover_refines_finite_deck_cover

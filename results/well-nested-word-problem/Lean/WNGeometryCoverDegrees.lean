import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.Tactic.Group

/-! In a normal finite cover, all elevations of one cyclic direction
have the same degree. Their number times that degree is the cover
index, with explicit representatives of all double cosets. -/
namespace WellNestedWordProblem.Geometry.TreeSplitting
variable {G:Type} [Group G]

theorem normal_cover_directions (H:Subgroup G) [H.Normal] [H.FiniteIndex] (d:G) :
    ∃(m:Nat) (F:Finset G),0<m ∧ F.card*m=H.index ∧
      (∀t:G,∀n:Int,t*d^n*t⁻¹∈H ↔ (m:Int)∣n) ∧
      (∀g:G,∃t∈F,∃h:H,∃n:Int,g=h.val*t*d^n) ∧
      (∀t∈F,∀u∈F,∀h:H,∀n:Int,t=h.val*u*d^n → t=u) := by
  classical
  let Q:=G⧸H
  let π:G→*Q:=QuotientGroup.mk' H
  let z:=π d
  let C:=Subgroup.zpowers z
  let Y:=Q⧸C
  let _ : Fintype Y:=Fintype.ofFinite _
  have surj:Function.Surjective π:=QuotientGroup.mk'_surjective H
  let rep (y:Y):G:=(surj y.out).choose
  have spec (y:Y):π (rep y)=y.out:=(surj y.out).choose_spec
  let coord (g:G):Y:=QuotientGroup.mk (π g)
  have label (y:Y):coord (rep y)=y := by
    change QuotientGroup.mk (π (rep y))=y; rw [spec]; exact QuotientGroup.out_eq' y
  have inj:Function.Injective rep:=Function.LeftInverse.injective label
  let F:=Finset.univ.image rep
  refine ⟨orderOf z,F,orderOf_pos z,?_,?_,?_,?_⟩
  · have fc:F.card=Nat.card Y:=by
      rw [Nat.card_eq_fintype_card]; exact (Finset.card_image_of_injective _ inj).trans Finset.card_univ
    rw [fc,←Nat.card_zpowers, Nat.mul_comm]
    exact C.card_mul_index
  · intro t n
    have ker:π (t*d^n*t⁻¹)=1 ↔ t*d^n*t⁻¹∈H:=QuotientGroup.eq_one_iff _
    rw [←ker,orderOf_dvd_iff_zpow_eq_one,map_mul,map_mul,map_inv,map_zpow]
    change π t*z^n*(π t)⁻¹=1 ↔ z^n=1
    constructor
    · intro eq
      calc z^n = (π t)⁻¹*(π t*z^n*(π t)⁻¹)*π t := by group
           _ = 1 := by rw [eq]; group
    · intro eq; simp [eq]
  · intro g
    let u:=rep (coord g)
    have eq:coord u=coord g:=label (coord g)
    obtain ⟨n,pow⟩:=QuotientGroup.eq.mp eq
    change z^n=(π u)⁻¹*π g at pow
    have right:π g=π u*z^n:=by rw [pow]; group
    let h:=g*(u*d^n)⁻¹
    have mem:h∈H:=by
      apply (QuotientGroup.eq_one_iff _).mp
      change π (g*(u*d^n)⁻¹)=1
      rw [map_mul,map_inv,map_mul,map_zpow,right]; exact mul_inv_cancel _
    exact ⟨u,Finset.mem_image.mpr ⟨coord g,Finset.mem_univ _,rfl⟩,⟨h,mem⟩,n,by dsimp [h]; group⟩
  · intro t ht u hu h n eq
    obtain ⟨y,_,rfl⟩:=Finset.mem_image.mp ht
    obtain ⟨v,_,rfl⟩:=Finset.mem_image.mp hu
    apply congrArg rep
    rw [←label y,←label v]
    change QuotientGroup.mk (π (rep y))=QuotientGroup.mk (π (rep v))
    symm; apply QuotientGroup.eq.mpr
    have ih:π h.val=1:=(QuotientGroup.eq_one_iff _).mpr h.property
    rw [eq,map_mul,map_mul,map_zpow,ih,one_mul,inv_mul_cancel_left]
    exact ⟨n,rfl⟩

#print axioms normal_cover_directions
end WellNestedWordProblem.Geometry.TreeSplitting

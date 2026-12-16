import WNPlaneCyclic
import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
import Mathlib.GroupTheory.FreeGroup.Reduce

/-! Identify the project's reduced-word and finite-transversal definition
with a finite-index subgroup satisfying Mathlib's standard IsFreeGroup. -/
namespace WellNestedWordProblem.FreeIndex
open MullerSchupp.FreeWordProblem MullerSchupp.VirtuallyFreeWords WNPlane
open MullerSchupp.GrammarDifferences (read)
attribute [local instance] WNPlane.projectInstance
variable {B G : Type} [Group G]

private theorem to_reduced (w : List (Signed B)) (ok : Reduced w) : FreeGroup.IsReduced w := by
  rw [FreeGroup.IsReduced,List.isChain_iff_forall_rel_of_append_cons_cons]
  rintro ⟨x,b⟩ ⟨y,c⟩ u v eq rfl
  rw [eq_comm,←Bool.ne_not]
  rintro rfl
  exact ok ⟨u,(x,b),v,eq⟩

private theorem read_mk (f : FreeGroup B→*G) (w : List (Signed B)) :
    read (letter (fun i => (f (FreeGroup.of i))⁻¹)) w=f (FreeGroup.mk w) := by
  induction w with
  | nil => exact (map_one f).symm
  | cons a w ih =>
    have e : FreeGroup.mk (a::w)=FreeGroup.mk [a]*FreeGroup.mk w := rfl
    rw [e,map_mul]
    change letter _ a * read _ w=_
    rw [ih]
    congr 1
    obtain ⟨b,s⟩ := a
    cases s with
    | false =>
      change _=f ((FreeGroup.of b)⁻¹); exact (map_inv _ _).symm
    | true => change ((f (FreeGroup.of b))⁻¹)⁻¹=f (FreeGroup.of b); simp

theorem lift_eval (b : B→G) (w : List (Signed B)) :
    FreeGroup.lift (fun i => (b i)⁻¹) (FreeGroup.mk w)=read (letter b) w := by
  simpa only [FreeGroup.lift_apply_of,inv_inv] using (read_mk (FreeGroup.lift (fun i => (b i)⁻¹)) w).symm

theorem injective_of_free {b : B→G} (free : FreeOn b) : Function.Injective (FreeGroup.lift (fun i => (b i)⁻¹)) := by
  classical
  let f := FreeGroup.lift (fun i => (b i)⁻¹)
  apply f.ker_eq_bot_iff.mp
  apply bot_unique
  intro x (hx : f x=1)
  change x=1
  have good : Reduced x.toWord := by
    rintro ⟨u,⟨a,s⟩,v,eq⟩
    exact FreeGroup.reduce.not ((FreeGroup.reduce_toWord x).trans eq)
  apply FreeGroup.toWord_eq_nil_iff.mp
  apply free _ good
  rw [←lift_eval,FreeGroup.mk_toWord]
  exact hx

theorem free_of_injective (f : FreeGroup B→*G) (inj : Function.Injective f) :
    FreeOn (fun i => (f (FreeGroup.of i))⁻¹) := by
  classical
  intro w red one
  rw [read_mk] at one
  have h : FreeGroup.mk w=1 := inj (one.trans (map_one f).symm)
  have eq := congrArg FreeGroup.toWord h
  simpa [FreeGroup.toWord_mk,(to_reduced w red).reduce_eq] using eq

/-- An embedded free group whose image has finite index is virtually free
in the word-problem project's sense. -/
theorem of_free_embedding (f : FreeGroup B→*G) (inj : Function.Injective f) (idx : f.range.FiniteIndex) :
    IsVirtuallyFree G := by
  classical
  obtain ⟨rs,rep⟩ := right_reps f.range
  refine ⟨B,_,free_of_injective f inj,rs,?_⟩
  intro x
  obtain ⟨r,hr,y,hy⟩ := rep x
  refine ⟨r,hr,y.toWord,?_⟩
  change x=read (letter _) y.toWord*r
  rw [read_mk,FreeGroup.mk_toWord,hy,inv_mul_cancel_right]

theorem isVirtuallyFree_iff_exists_finiteIndex_and_isFreeGroup (G : Type) [Group G] :
    IsVirtuallyFree G ↔ ∃ H : Subgroup G,H.FiniteIndex ∧ IsFreeGroup H := by
  classical
  constructor
  · rintro ⟨B,b,free,rs,rep⟩
    let f := FreeGroup.lift (fun i => (b i)⁻¹)
    have inj := injective_of_free free
    refine ⟨f.range,?_,IsFreeGroup.ofMulEquiv (MonoidHom.ofInjective inj)⟩
    let proj (r : rs.toFinset) : G⧸f.range := ↑(r.val⁻¹)
    have sur : Function.Surjective proj := by
      intro q
      obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨r,hr,w,e⟩ := rep g⁻¹
      refine ⟨⟨r,List.mem_toFinset.mpr hr⟩,?_⟩
      apply QuotientGroup.eq.mpr
      change (r⁻¹)⁻¹*g∈f.range
      refine ⟨(FreeGroup.mk w)⁻¹,?_⟩
      change g⁻¹=read (letter b) w*r at e
      have gval := congrArg Inv.inv e
      rw [inv_inv,mul_inv_rev] at gval
      rw [map_inv,show f (FreeGroup.mk w)=read (letter b) w from lift_eval b w,gval,inv_inv,mul_inv_cancel_left]
    let _ := Finite.of_surjective proj sur
    exact Subgroup.finiteIndex_of_finite_quotient
  · rintro ⟨H,idx,hfree⟩
    let e := IsFreeGroup.mulEquiv H
    let f := H.subtype.comp e.toMonoidHom
    have ran : f.range=H := by
      apply le_antisymm
      · rintro _ ⟨x,rfl⟩; exact (e x).property
      · intro x hx; exact ⟨e.symm ⟨x,hx⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩
    exact of_free_embedding f (H.subtype_injective.comp e.injective) (by rwa [ran])

#print axioms isVirtuallyFree_iff_exists_finiteIndex_and_isFreeGroup
end WellNestedWordProblem.FreeIndex

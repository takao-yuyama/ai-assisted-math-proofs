import WNGeometryRelativeBall
import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-! The finite lists of linear sets used by the relative-metric proof are
the usual semilinear sets, in mathlib's additive commutative monoid. -/
namespace WellNestedWordProblem.Geometry.Presburger
open scoped Pointwise
open WellNestedWordProblem.Geometry.Semilinear (Vector)
variable {C : Type}

private theorem sum_apply (l : List (Vector C)) (i : C) : l.sum i = Semilinear.total l i := by
  induction l with
  | nil => rfl
  | cons v l ih => simp [Semilinear.total,List.sum_cons,ih]

private theorem closure_list {s : Finset (Vector C)} {x : Vector C}
    (hx : x∈AddSubmonoid.closure (s : Set (Vector C))) :
    ∃ l : List (Vector C), (∀ v∈l, v∈s) ∧ l.sum=x := by
  induction hx using AddSubmonoid.closure_induction with
  | mem x h => exact ⟨[x],by simpa using h,by simp⟩
  | zero => exact ⟨[],by simp,rfl⟩
  | add _ _ _ _ hu hv =>
    obtain ⟨u,uu,rfl⟩ := hu
    obtain ⟨v,vv,rfl⟩ := hv
    exact ⟨u++v,fun x hx => (List.mem_append.mp hx).elim (uu _) (vv _),List.sum_append⟩

private theorem list_closure (s : Finset (Vector C)) (l : List (Vector C)) (h : ∀ v∈l, v∈s) :
    l.sum∈AddSubmonoid.closure (s : Set (Vector C)) := by
  induction l with
  | nil => exact AddSubmonoid.zero_mem _
  | cons v l ih =>
    exact AddSubmonoid.add_mem _ (AddSubmonoid.subset_closure (h v (by simp)))
      (ih (fun u hu => h _ (by simp [hu])))

private theorem linear_coords (a : Vector C) (s : Finset (Vector C)) (v : Vector C) :
    v∈a +ᵥ (AddSubmonoid.closure (s : Set (Vector C)) : Set (Vector C)) ↔ Semilinear.linear a s.toList v := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨l,hl,rfl⟩ := closure_list hy
    exact ⟨l,fun x hx => Finset.mem_toList.mpr (hl _ hx),fun i => by
      change a i + l.sum i = a i + _; rw [sum_apply]⟩
  · rintro ⟨l,hl,eq⟩
    refine ⟨l.sum,list_closure s l (fun x hx => Finset.mem_toList.mp (hl _ hx)),?_⟩
    funext i
    change a i + l.sum i = v i
    rw [sum_apply,eq i]

theorem list_form {P : Vector C → Prop} (h : IsSemilinearSet {v | P v}) : Semilinear.Set P := by
  classical
  obtain ⟨S,linear,e⟩ := isSemilinearSet_iff.mp h
  let chart (t : Set (Vector C)) := if ht : IsLinearSet t then
    let a := Classical.choose (isLinearSet_iff.mp ht)
    let s := Classical.choose (Classical.choose_spec (isLinearSet_iff.mp ht))
    (a,s.toList)
    else (0,[])
  have spec (t : Set (Vector C)) (ht : IsLinearSet t) (v : Vector C) :
      v∈t ↔ Semilinear.linear (chart t).1 (chart t).2 v := by
    let a := Classical.choose (isLinearSet_iff.mp ht)
    let s := Classical.choose (Classical.choose_spec (isLinearSet_iff.mp ht))
    have et : t = a +ᵥ (AddSubmonoid.closure (s : Set (Vector C)) : Set (Vector C)) :=
      Classical.choose_spec (Classical.choose_spec (isLinearSet_iff.mp ht))
    simpa [chart,ht,a,s] using (show v∈t ↔ Semilinear.linear a s.toList v by
      rw [et]; exact linear_coords a s v)
  refine ⟨S.toList.map chart,?_⟩
  intro v
  change v∈{v | P v} ↔ _
  rw [e,Set.mem_sUnion]
  constructor
  · rintro ⟨t,ht,vt⟩
    exact ⟨chart t,List.mem_map.mpr ⟨t,Finset.mem_toList.mpr ht,rfl⟩,(spec _ (linear t ht) v).mp vt⟩
  · rintro ⟨c,hc,vc⟩
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hc
    exact ⟨t,Finset.mem_toList.mp ht,(spec _ (linear _ (Finset.mem_toList.mp ht)) v).mpr vc⟩

#print axioms list_form
end WellNestedWordProblem.Geometry.Presburger

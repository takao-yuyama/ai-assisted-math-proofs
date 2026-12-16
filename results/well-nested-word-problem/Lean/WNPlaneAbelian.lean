import WNPlaneCyclic
import WNSufficiency
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Schreier
import Mathlib.GroupTheory.SpecificGroups.VirtuallyCyclic

/-! The full classification for finitely generated virtually abelian groups.
The marked group's finite generation, the free-rank restriction, Schreier
finite generation, and the finite-index passage are all included. -/
namespace WNPlane
open WellNestedMCFG
open MullerSchupp.VirtuallyFreeWords (IsVirtuallyFree)
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.GrammarDifferences (read)
open MullerSchupp.GroupComparisons (GroupLaw)
open scoped IsMulCommutative

section Mathlib
attribute [local instance] projectInstance

theorem fg_of_marking {X T : Type} [Group X] {ev : T→X} (m : Marking ev) : Group.FG X := by
  let _ : Finite T := finite_of_list m.letters m.all
  apply Group.fg_iff.mpr
  refine ⟨Set.range ev,top_unique ?_,Set.finite_range _⟩
  intro x _
  obtain ⟨w,rfl⟩ := m.generates x
  induction w with
  | nil => exact Subgroup.one_mem _
  | cons a w ih => exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨a,rfl⟩) (ih trivial)

theorem virtually_free_of_vc (X : Type) [Group X] [Group.IsVirtuallyCyclic X] : IsVirtuallyFree X := by
  obtain ⟨H,hc,hi⟩ := Group.IsVirtuallyCyclic.exists_isCyclic_and_finiteIndex X
  apply finite_index_extension H
  cases finite_or_infinite H with
  | inl hf => exact finite_free
  | inr inf =>
    let e : Multiplicative ℤ ≃* H := intCyclicMulEquiv
    let f (n : ℤ) : H := e (Multiplicative.ofAdd n)
    apply cyclic_cover_free f (e.injective.comp Multiplicative.ofAdd.injective) e.map_one
      (fun a b => e.map_mul _ _) [1]
    intro x
    exact ⟨1,by simp,(e.symm x).toAdd,by change x=e (e.symm x) * 1; simp⟩

theorem vc_of_finite_index {X : Type} [Group X] (H : Subgroup X) [H.FiniteIndex]
    [Group.IsVirtuallyCyclic H] : Group.IsVirtuallyCyclic X := by
  obtain ⟨K,hc,hi⟩ := Group.IsVirtuallyCyclic.exists_isCyclic_and_finiteIndex H
  exact ⟨K.map H.subtype, isCyclic_of_surjective _ (H.subtype.subgroupMap_surjective K),
    ⟨by rw [Subgroup.index_map_subtype]; exact mul_ne_zero hi.index_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := H))⟩⟩

private def insertPair {J : Type} [DecidableEq J] (i j : J) (z : ℤ×ℤ) (l : J) : Multiplicative ℤ :=
  if l=i then Multiplicative.ofAdd z.1 else if l=j then Multiplicative.ofAdd z.2 else 1

private theorem plane_of_coordinates {X J F : Type} [Group X] [Group F] [DecidableEq J]
    (e : X ≃* (J → Multiplicative ℤ) × F) (i j : J) (ne : i≠j) : Nonempty (PlaneEmbedding X) := by
  let f (z : ℤ×ℤ) : X := e.symm (insertPair i j z,1)
  refine ⟨⟨f,?_,?_,?_⟩⟩
  · intro a b h
    have he := congrArg Prod.fst (e.symm.injective h)
    exact Prod.ext (by simpa [insertPair] using congrFun he i)
      (by simpa [insertPair,Ne.symm ne] using congrFun he j)
  · apply e.injective
    change e (e.symm _) = e 1
    rw [e.apply_symm_apply,e.map_one]
    refine Prod.ext ?_ rfl
    funext l
    by_cases h : l=i <;> by_cases h' : l=j <;> simp [insertPair,h,h']
  · intro a b
    change e.symm (_,_)=e.symm (_,_) * e.symm (_,_)
    rw [←e.symm.map_mul]
    apply congrArg e.symm
    apply Prod.ext _ (by simp)
    funext l
    by_cases h : l=i <;> by_cases h' : l=j <;> simp [insertPair,h,h',Ne.symm ne]

/-- In a finitely generated abelian group, absence of a plane forces a
finite-index cyclic subgroup, without a torsion-free hypothesis. -/
theorem abelian_vc_of_no_plane (X : Type) [CommGroup X] [Group.FG X]
    (no : ¬ Nonempty (PlaneEmbedding X)) : Group.IsVirtuallyCyclic X := by
  classical
  obtain ⟨I,J,fi,fj,p,prime,e,⟨d⟩⟩ := CommGroup.equiv_free_prod_prod_multiplicative_zmod X
  let F := (i : I) → Multiplicative (ZMod (p i ^ e i))
  let _ (i : I) : NeZero (p i ^ e i) := ⟨pow_ne_zero _ (prime i).ne_zero⟩
  let _ : Subsingleton J := ⟨fun i j => by by_contra h; exact no (plane_of_coordinates d i j h)⟩
  let constZ : Multiplicative ℤ →* (J→Multiplicative ℤ) :=
    {toFun := fun n _ => n, map_one' := rfl, map_mul' := fun _ _ => rfl}
  have onto : Function.Surjective constZ := by
    intro v; by_cases h : Nonempty J
    · obtain ⟨j⟩ := h
      exact ⟨v j,funext (fun i => congrArg v (Subsingleton.elim j i))⟩
    · exact ⟨1,funext (fun i => False.elim (h ⟨i⟩))⟩
  let _ : IsCyclic (J → Multiplicative ℤ) := isCyclic_of_surjective constZ onto
  let π : X →* F := (MonoidHom.snd (J → Multiplicative ℤ) F).comp d.toMonoidHom
  let first : π.ker →* (J → Multiplicative ℤ) := ((MonoidHom.fst _ F).comp d.toMonoidHom).comp π.ker.subtype
  have inject : Function.Injective first := by
    intro x y h
    apply Subtype.ext
    apply d.injective
    apply Prod.ext h
    exact x.property.trans y.property.symm
  exact ⟨π.ker,isCyclic_of_injective first inject,inferInstance⟩

theorem vc_of_virtually_abelian_no_plane {X : Type} [Group X] [Group.FG X]
    (H : Subgroup X) [H.FiniteIndex] [IsMulCommutative H]
    (no : ¬ Nonempty (PlaneEmbedding X)) : Group.IsVirtuallyCyclic X := by
  have inside : ¬ Nonempty (PlaneEmbedding H) := by
    rintro ⟨p⟩
    exact no ⟨⟨fun z => (p.toFun z : X),Subtype.val_injective.comp p.injective,
      congrArg Subtype.val p.zero,fun u v => congrArg Subtype.val (p.add u v)⟩⟩
  let _ : Group.IsVirtuallyCyclic H := abelian_vc_of_no_plane H inside
  exact vc_of_finite_index H

theorem virtually_abelian_iff {X T : Type} [Group X] {ev : T→X} (m : Marking ev)
    (H : Subgroup X) [H.FiniteIndex] [IsMulCommutative H] :
    IsWellNestedMCFL {w | read ev w=GroupLaw.one} ↔ IsVirtuallyFree X := by
  constructor
  · intro wn
    let _ : Group.FG X := fg_of_marking m
    let _ : Group.IsVirtuallyCyclic X := vc_of_virtually_abelian_no_plane H (no_plane m wn)
    exact virtually_free_of_vc X
  · exact WellNestedWordProblem.Sufficiency.isWellNestedMCFL_of_isVirtuallyFree m

theorem virtually_abelian_iff_vc {X T : Type} [Group X] {ev : T→X} (m : Marking ev)
    (H : Subgroup X) [H.FiniteIndex] [IsMulCommutative H] :
    IsWellNestedMCFL {w | read ev w=GroupLaw.one} ↔ Group.IsVirtuallyCyclic X := by
  constructor
  · intro h
    let _ : Group.FG X := fg_of_marking m
    exact vc_of_virtually_abelian_no_plane H (no_plane m h)
  · intro h; exact WellNestedWordProblem.Sufficiency.isWellNestedMCFL_of_isVirtuallyFree m (virtually_free_of_vc X)

end Mathlib

#print axioms virtually_abelian_iff
end WNPlane

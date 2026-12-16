import WNPlaneUniformConjugacy
import WNPlaneCyclicIndex

/-! A finite-index restriction preserves the distinction between
virtually cyclic and non-virtually-cyclic images. A small image becomes
trivial or lies in an actual infinite cyclic subgroup after restriction. -/
namespace WNPlane.VirtualCentralizer
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.GrammarDifferences (read)
open MullerSchupp.ParentCosets (InfiniteOrder)
open WellNestedMCFG
attribute [local instance] WNPlane.projectInstance
variable {F G T : Type} [Group F] [Group G]

theorem vc_restrict_iff (f:F→*G) (N:Subgroup F) (ni:N.FiniteIndex) :
    Group.IsVirtuallyCyclic (f.comp N.subtype).range ↔ Group.IsVirtuallyCyclic f.range := by
  let r := f.comp N.subtype
  let K := N.map f.rangeRestrict
  have le : r.range ≤ f.range := by rintro _ ⟨x,rfl⟩; exact ⟨x.val,rfl⟩
  constructor
  · intro small
    let j : K→*G := f.range.subtype.comp K.subtype
    have sub (x:K) : j x∈r.range := by
      obtain ⟨y,hy,eq⟩ := x.property
      exact ⟨⟨y,hy⟩,congrArg Subtype.val eq⟩
    let k := j.codRestrict r.range sub
    have _ : Group.IsVirtuallyCyclic K := Group.IsVirtuallyCyclic.of_injective k (by
      intro x y e; apply Subtype.ext; apply Subtype.ext; exact congrArg (fun z : r.range => (z:G)) e)
    let ki : K.FiniteIndex := Subgroup.FiniteIndex.map_of_surjective N f.rangeRestrict_surjective
    obtain ⟨C,cyc,ci⟩ := Group.IsVirtuallyCyclic.exists_isCyclic_and_finiteIndex K
    exact ⟨⟨C.map K.subtype,isCyclic_of_surjective _ (K.subtype.subgroupMap_surjective C),lift_index K ki C ci⟩⟩
  · intro small
    exact Group.IsVirtuallyCyclic.of_injective (Subgroup.inclusion le) (Subgroup.inclusion_injective le)

def SmallOn (f:F→*G) (H:Subgroup F) : Prop :=
  (∀x∈H,f x=1) ∨ ∃a:G,InfiniteOrder a ∧ ∀x∈H,f x∈Subgroup.zpowers a

theorem prepare_small [Group.FG F] (tf : TorsionFiniteWP) {ev:T→G} (m : Marking ev)
    (wp : IsWellNestedMCFL {w | read ev w=1}) (f:F→*G) (small : Group.IsVirtuallyCyclic f.range) :
    ∃H:Subgroup F,H.FiniteIndex ∧ SmallOn f H := by
  classical
  by_cases exists_ : ∃t:F,¬IsOfFinOrder (f t)
  · obtain ⟨t,inf⟩ := exists_
    let a := f.rangeRestrict t
    have inf' : ¬IsOfFinOrder a := by
      intro h
      obtain ⟨n,pos,one⟩ := h.exists_pow_eq_one
      exact inf (isOfFinOrder_iff_pow_eq_one.mpr ⟨n,pos,congrArg Subtype.val one⟩)
    let _ := finite_index_of_infinite_axis a inf'
    let H := (Subgroup.zpowers a).comap f.rangeRestrict
    refine ⟨H,inferInstance,Or.inr ⟨f t,(MapDirections.infinite_iff _).mpr inf,?_⟩⟩
    intro x hx
    obtain ⟨n,eq⟩ := hx
    exact ⟨n,congrArg Subtype.val eq⟩
  · push Not at exists_
    have tor : IsMulTorsion f.range := by
      rintro ⟨x,y,rfl⟩
      obtain ⟨n,pos,one⟩ := (exists_ y).exists_pow_eq_one
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,pos,Subtype.ext one⟩
    let _ := MapDirections.torsion_subgroup tf m wp f.range tor
    exact ⟨f.rangeRestrict.ker,Subgroup.finiteIndex_ker _,Or.inl (fun _ h => congrArg Subtype.val h)⟩

#print axioms prepare_small
end WNPlane.VirtualCentralizer

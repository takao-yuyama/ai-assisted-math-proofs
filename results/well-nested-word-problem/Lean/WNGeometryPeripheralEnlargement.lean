import WNGeometryCombination
import WNGeometryFiniteAmalgam
import WNGeometryQuasiconvexGenerators
import Mathlib.GroupTheory.Schreier
import WNPlaneCyclicIndex

/-! Enlarging a quasiconvex virtually free subgroup to cover one
peripheral subgroup by finitely many right cosets. -/
namespace WellNestedWordProblem.Geometry.Quasiconvex
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup

theorem finite_or_index {X:Type} [Group X] [Group.IsVirtuallyCyclic X] (L:Subgroup X) :
    Finite L ∨ L.FiniteIndex := by
  classical
  by_cases axis : ∃x:L,¬ IsOfFinOrder x.val
  · obtain ⟨x,inf⟩ := axis
    let _ := WNPlane.finite_index_of_infinite_axis x.val inf
    exact .inr (Subgroup.finiteIndex_of_le (Subgroup.zpowers_le.mpr x.property))
  · have torsion (x:L) : IsOfFinOrder x.val := by by_contra e; exact axis ⟨x,e⟩
    obtain ⟨C,cyc,idx⟩ := Group.IsVirtuallyCyclic.exists_isCyclic_and_finiteIndex L
    obtain ⟨a,gen⟩ := isCyclic_iff_exists_zpowers_eq_top.mp cyc
    obtain ⟨n,pos,e⟩ := isOfFinOrder_iff_pow_eq_one.mp (torsion a.val)
    have ord : IsOfFinOrder a := isOfFinOrder_iff_pow_eq_one.mpr ⟨n,pos,Subtype.ext (Subtype.ext e)⟩
    have fin : Finite (⊤ : Subgroup C) := gen ▸ ord.finite_zpowers
    have fc : Finite C := Finite.of_injective (fun c:C => (⟨c,Subgroup.mem_top _⟩ : (⊤ : Subgroup C)))
      (fun a b z=>congrArg Subtype.val z)
    exact .inl ((Subgroup.finite_iff_finite_and_finiteIndex C).mpr ⟨fc,idx⟩)

variable {G T : Type} [GroupLaw G] {ev:T→G}
abbrev FreeSub {X:Type} [Group X] (H:Subgroup X) := @MullerSchupp.VirtuallyFreeWords.IsVirtuallyFree H (WNPlane.projectLaw H)

/-- The old subgroup is contained in the new one, which is quasiconvex and
virtually free and covers all of J in finitely many right cosets. -/
theorem enlarge (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (H J:Subgroup G) [Group.IsVirtuallyCyclic J] {P Q:Nat}
    (qh:IsQuasiconvex m H P) (qj:IsQuasiconvex m J Q) (fre:FreeSub H)
    (malnormal:∀h,h∉J → Finite (J⊓J.map (MulAut.conj h).toMonoidHom:Subgroup G)) :
    ∃ V:Subgroup G,H≤V ∧ (∃R,IsQuasiconvex m V R) ∧ FreeSub V ∧
      ∃rs:List G,∀x∈J,∃r∈rs,x*r⁻¹∈V := by
  classical
  let D := H.subgroupOf J
  rcases finite_or_index D with finite|index
  · let _ : Finite (H⊓J:Subgroup G) := Finite.of_injective
      (fun x:(H⊓J:Subgroup G) => (⟨⟨x.val,x.property.2⟩,x.property.1⟩:D))
      (fun a b e=>Subtype.ext (congrArg (fun y:D=>y.val.val) e))
    obtain ⟨Z,cz,iz⟩ := Group.IsVirtuallyCyclic.exists_isCyclic_and_finiteIndex J
    obtain ⟨J₀,fi,same,convex,normal,_⟩ := quasiconvex_amalgam m C hyp H J qh qj malnormal Z
    let K := J₀.map J.subtype
    have sub : K≤J := by rintro _ ⟨x,_,rfl⟩; exact x.property
    let _ : Group.IsVirtuallyCyclic K := Group.IsVirtuallyCyclic.of_injective (Subgroup.inclusion sub) (Subgroup.inclusion_injective sub)
    let _ : Group.FG H := (Group.fg_iff_subgroup_fg _).mpr (finite_generators m H P qh)
    let _ : Group.FG J := (Group.fg_iff_subgroup_fg _).mpr (finite_generators m J Q qj)
    let equiv := J₀.equivMapOfInjective J.subtype J.subtype_injective
    let _ : Group.FG K := Group.fg_of_surjective (f:=equiv.toMonoidHom) equiv.surjective
    let _ : Finite (H⊓K:Subgroup G) := same ▸ inferInstanceAs (Finite (H⊓J:Subgroup G))
    have free := AmalgamGrammar.virtually_free H K normal fre (WNPlane.virtually_free_of_vc K)
    obtain ⟨rs,cover⟩ := WNPlane.right_reps J₀
    refine ⟨H⊔K,le_sup_left,convex,free,rs.map Subtype.val,?_⟩
    intro x hx
    obtain ⟨r,hr,member⟩ := cover ⟨x,hx⟩
    exact ⟨r.val,List.mem_map_of_mem hr,(show K≤H⊔K from le_sup_right) (show x*r.val⁻¹∈K from ⟨(⟨x,hx⟩:J)*r⁻¹,member,rfl⟩)⟩
  · obtain ⟨rs,cover⟩ := WNPlane.right_reps D
    refine ⟨H,le_refl _,⟨P,qh⟩,fre,rs.map Subtype.val,?_⟩
    intro x hx
    obtain ⟨r,hr,h⟩ := cover ⟨x,hx⟩
    exact ⟨r.val,List.mem_map_of_mem hr,h⟩

#print axioms enlarge
end WellNestedWordProblem.Geometry.Quasiconvex

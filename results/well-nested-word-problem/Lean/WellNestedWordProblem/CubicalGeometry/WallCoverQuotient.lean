import WellNestedWordProblem.CubicalGeometry.CoorientationTests
import WellNestedWordProblem.CubicalGeometry.TorsionPatternTests
import WellNestedWordProblem.CubicalGeometry.FinitePeripheralQuotients

/-! For a finite quasiconvex family and specified finite-index
subgroups, one quotient makes all the groups finite and makes the
kernel act through the specified subgroups on every stabilizer.
It separates any specified finite list of wall cosets as well. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup
variable {G T I:Type} [GroupLaw G] [Fintype I] {ev:T→G}

theorem wall_cover_quotient {P:GroupProperty} (cls:LocalFillingClass P) (m:Marking ev)
    (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C) (H:I→Subgroup G) (qc:∀i,∃Q,IsQuasiconvex m (H i) Q)
    (U:(i:I)→Subgroup (H i)) [∀i,(U i).FiniteIndex]
    (good:∀j,P (expandedFamily H U j) (expandedFamily H U j).toGroup)
    (s:Finset G) (near:Finset (I×G)):
    ∃(A:Type) (gr:GroupLaw A),letI:=gr
      ∃π:G→*A,Function.Surjective π ∧
      (∃(B:Type) (e:B→A) (v:Marking e) (δ:Nat),Rips.FourPoint (wordDistance v) δ) ∧
      (∀i,Finite ((H i).map π)) ∧ (∀i,π.ker.comap (H i).subtype≤U i) ∧
      (∀(j:I×G),j∈near → (π j.2∈(H j.1).map π ↔ j.2∈H j.1)) ∧
      Set.InjOn π (s:Set G) ∧ ∀x∈π.ker,IsOfFinOrder x → x=1:=by
  classical
  let F:=expandedFamily H U
  let test (j:I×G):Pattern G (I⊕I):=[.inl j.2⁻¹,.inr (.inl j.1)]
  obtain ⟨ct,orient⟩:=coorientation_tests H U
  obtain ⟨tt,safe⟩:=finite_torsion_tests m C hyp F s
  obtain ⟨A,gr,data_⟩:=finite_peripheral_quotient cls m C hyp F (subfamily_convex H U m qc)
    good (ct ∪ tt ∪ near.image test)
  let _:=gr
  obtain ⟨π,sur,hyper,small,_,keep⟩:=data_
  obtain ⟨inj,nt⟩:=safe π (fun w hw=>keep w (Finset.mem_union_left _ (Finset.mem_union_right _ hw)))
  refine ⟨A,gr,π,sur,hyper,fun i=>small (.inl i),
    orient π (fun w hw=>keep w (Finset.mem_union_left _ (Finset.mem_union_left _ hw))),?_,inj,nt⟩
  intro j hj
  exact ⟨detects_membership F π (.inl j.1) j.2 (keep _ (Finset.mem_union_right _ (Finset.mem_image_of_mem test hj))),
    fun h=>⟨_,h,rfl⟩⟩

#print axioms wall_cover_quotient
end WellNestedWordProblem.CubicalGeometry.Depth

import WellNestedWordProblem.CubicalGeometry.FiniteMembershipTests
import WNGeometryAlternatingQuasiconvex

/-! A finite membership list for the orientation subgroups ensures
that the kernel preserves each coorientation. The same argument works
for any prescribed finite-index subgroup, including a nonnormal one. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth
open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup
variable {G I:Type} [GroupLaw G] [Fintype I]
variable (H:I→Subgroup G) (U:(i:I)→Subgroup (H i)) [∀i,(U i).FiniteIndex]

def expandedFamily (j:I⊕I):Subgroup G:=Sum.elim H (fun i=>(U i).map (H i).subtype) j

theorem subfamily_convex {T:Type} {ev:T→G} (m:MullerSchupp.CenterGeometry.Marking ev) (qc:∀i,∃Q,IsQuasiconvex m (H i) Q):
    ∀j,∃Q,IsQuasiconvex m (expandedFamily H U j) Q:=by
  rintro (i|i)
  · exact qc i
  · obtain ⟨Q,conv⟩:=qc i
    obtain ⟨R,near⟩:=finite_index_near m (H i) (U i)
    have inside:(U i).map (H i).subtype≤H i:=by
      rintro _ ⟨h,_,rfl⟩; exact h.property
    refine ⟨Q+R,?_⟩
    intro a hx hy t ht
    obtain ⟨h,hh,d⟩:=conv a (inside hx) (inside hy) t ht
    obtain ⟨u,hu,d'⟩:=near h hh
    exact ⟨u,hu,((wordDistance m).triangle _ _ _).trans (Nat.add_le_add d d')⟩

theorem coorientation_tests:
    ∃ts:Finset (Pattern G (I⊕I)),∀{A:Type} [Group A] (π:G→*A),
      (∀w∈ts,ExactPattern (expandedFamily H U) w π) →
      ∀i,π.ker.comap (H i).subtype≤U i:=by
  classical
  letI (i:I):Fintype (H i⧸U i):=Fintype.ofFinite _
  let test (j:(i:I)×(H i⧸U i)):Pattern G (I⊕I):=[.inl j.2.out.val⁻¹,.inr (.inr j.1)]
  refine ⟨Finset.univ.image test,?_⟩
  intro A _ π safe i g killed
  let q:H i⧸U i:=↑g
  let r:=q.out
  have dr:r⁻¹*g∈U i:=QuotientGroup.leftRel_apply.mp (Quotient.exact q.out_eq)
  let K:=(U i).map (H i).subtype
  have mapped:π (r.val⁻¹*g.val)∈K.map π:=⟨_,⟨r⁻¹*g,dr,rfl⟩,rfl⟩
  have gone:π g.val=1:=killed
  have im:π r.val∈K.map π:=by
    apply (K.map π).inv_mem_iff.mp
    simpa [map_mul,map_inv,gone] using mapped
  have old:=detects_membership (expandedFamily H U) π (.inr i) r.val
    (safe _ (Finset.mem_image_of_mem test (Finset.mem_univ ⟨i,q⟩))) im
  obtain ⟨a,ha,eq⟩:=old
  have rr:r∈U i:=(Subtype.ext eq:a=r) ▸ ha
  simpa using (U i).mul_mem rr dr

#print axioms subfamily_convex
#print axioms coorientation_tests
end WellNestedWordProblem.CubicalGeometry.Depth

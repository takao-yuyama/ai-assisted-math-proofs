import WNGeometryFiberLimitSets
import WNGeometryDensePoles

/-! Every nondegenerate fibre of a proper equivariant quotient of a
connected ordinary boundary has an infinite-index stabilizer. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open Set
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}
variable (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
local notation "Y" => Boundary (wordDistance m) (1:G)
local notation "β" => boundaryAction m C hyp

theorem infinite_index_fiber [ConnectedSpace Y] {Z:Type} [TopologicalSpace Z] [T1Space Z] [Nontrivial Z]
    (α:G→*Z≃ₜZ) (q:Y→Z) (cont:Continuous q) (onto:Function.Surjective q)
    (equiv:∀g x,q (β g x)=α g (q x)) (z:Z) (size:(q ⁻¹' {z}).Nontrivial):¬(fiberStabilizer α z).FiniteIndex:=by
  classical
  intro index
  let H:=fiberStabilizer α z
  let _ : H.FiniteIndex:=index
  let P:=range (fun g:G=>α g z)
  let val:=fun i:G⧸H=>α i.out z
  have part:∀g:G,α g z=val (g:G⧸H):=by
    intro g
    let i:G⧸H:=g
    have mem:i.out⁻¹*g∈H:=QuotientGroup.leftRel_apply.mp (Quotient.exact i.out_eq)
    have fix:α (i.out⁻¹*g) z=z:=mem
    have e:=congrArg (α i.out) fix
    simpa only [map_mul,Homeomorph.mul_apply,map_inv,Homeomorph.inv_apply,Homeomorph.apply_symm_apply] using e
  have pf:P.Finite:=(finite_range val).subset (by rintro _ ⟨g,rfl⟩;exact ⟨_,(part g).symm⟩)
  let S:=q ⁻¹' P
  obtain ⟨a,az,b,bz,ab⟩:=size
  have zp:z∈P:=⟨1,by simp⟩
  have dense:=dense_invariant m C hyp S a b ab (show q a∈P from (show q a=z from az) ▸ zp)
    (show q b∈P from (show q b=z from bz) ▸ zp) (by
      rintro g x ⟨h,hx⟩;change q (β g x)∈P;rw [equiv,←hx]
      exact ⟨g*h,by change α (g*h) z=α g (α h z);rw [map_mul,Homeomorph.mul_apply]⟩)
  have full:S=univ:=(show IsClosed S from pf.isClosed.preimage cont).closure_eq.symm.trans dense.closure_eq
  have pp:P=univ:=by
    apply eq_univ_of_forall;intro w;obtain ⟨x,rfl⟩:=onto w
    exact (show x∈S from full ▸ mem_univ _)
  let _ : Finite Z:=Finite.of_finite_univ (pp ▸ pf)
  let _ : DiscreteTopology Z:=inferInstance
  let _ : ConnectedSpace Z:=onto.connectedSpace cont
  exact nontrivial_univ.not_subsingleton (isPreconnected_univ.subsingleton : (univ:Set Z).Subsingleton)

#print axioms infinite_index_fiber
end WellNestedWordProblem.Geometry.RayBoundary

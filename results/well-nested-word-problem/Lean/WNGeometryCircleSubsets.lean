import WNGeometryCircleGluing
import Mathlib.Topology.Order.IntermediateValue

/-! Every subset of the ordinary circle with dense complement is
totally disconnected, using an interval chart away from an omitted
point. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open Set

theorem dense_compl_circle {X:Type} [TopologicalSpace X] (f:X≃ₜCircle) (S:Set X) (dense:Dense Sᶜ):
    IsTotallyDisconnected S:=by
  classical
  let T:=AddCircle (2:ℝ)
  let _ : Fact (0<(2:ℝ)):=⟨by norm_num⟩
  let e:X≃ₜT:=f.trans (AddCircle.homeomorphCircle (show (2:ℝ)≠0 by norm_num)).symm
  let A:=e '' S
  have d:Dense Aᶜ:=by rw [show Aᶜ=e '' Sᶜ from (e.image_compl _).symm]; exact e.surjective.denseRange.dense_image e.continuous dense
  obtain ⟨w,out⟩:=d.nonempty
  obtain ⟨t,eq⟩:∃t:ℝ,(t:T)=w:=QuotientAddGroup.mk'_surjective _ w
  let P:=AddCircle.openPartialHomeomorphCoe (2:ℝ) t
  have sub:A⊆P.target:=by intro v hv; change v≠(t:T); intro h; exact out ((h.trans eq) ▸ hv)
  let B:=P.symm '' A
  have small:IsTotallyDisconnected B:=by
    apply isTotallyDisconnected_iff_lt.mpr
    rintro x ⟨a,aa,rfl⟩ y ⟨b,bb,rfl⟩ less
    have source:Ioo (P.symm a) (P.symm b)⊆P.source:=by
      intro z hz; have l:=P.map_target (sub aa); have r:=P.map_target (sub bb)
      exact ⟨lt_trans l.1 hz.1,lt_trans hz.2 r.2⟩
    have op:IsOpen (P '' Ioo (P.symm a) (P.symm b)):=P.isOpen_image_of_subset_source isOpen_Ioo source
    obtain ⟨v,⟨z,zz,h⟩,away⟩:=d.inter_open_nonempty _ op ((nonempty_Ioo.mpr less).image _)
    refine ⟨z,?_,zz⟩
    rintro ⟨c,ca,e⟩; apply away
    have eq:P z=c:=e ▸ P.right_inv (sub ca)
    exact h ▸ eq.symm ▸ ca
  have td:IsTotallyDisconnected A:=by
    intro Z za con x xz y yz
    have incl:P.symm '' Z⊆B:=image_mono za
    have same:=small _ incl (con.image _ (P.continuousOn_invFun.mono (za.trans sub)))
    exact P.symm.injOn (sub (za xz)) (sub (za yz)) (same (mem_image_of_mem _ xz) (mem_image_of_mem _ yz))
  exact isTotallyDisconnected_of_image e.continuous.continuousOn e.injective td

#print axioms dense_compl_circle
end WellNestedWordProblem.Geometry.RayBoundary

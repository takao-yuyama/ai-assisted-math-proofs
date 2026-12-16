import WNGeometryRationalCutStabilizers
import WNGeometryGlobalCutCones

/-! Recentring any lift of a cut point in a locally connected quotient
produces two distinct endpoints in a single fibre. Thus a nontrivial
rational-cut quotient has a nondegenerate connected fibre. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open Set Filter Topology
variable {X:Type} [TopologicalSpace X]

theorem SingletonCut.puncture_disconnected {p:X} (A:SingletonCut p):¬IsPreconnected ({p}:Set X)ᶜ:=by
  intro conn
  let Z:=({p}:Set X)ᶜ
  have empty:Z∩(A.left∩A.right)=∅:=by rw [A.seam];exact compl_inter_self _
  have pin:p∈A.left∩A.right:=A.seam ▸ mem_singleton _
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp conn _ _ A.leftClosed A.rightClosed
      (A.cover ▸ subset_univ _) empty with l|r
  · obtain ⟨x,out⟩:=A.rightOnly;exact out (l (fun eq=>out ((show x=p from eq) ▸ pin.1)))
  · obtain ⟨x,out⟩:=A.leftOnly;exact out (r (fun eq=>out ((show x=p from eq) ▸ pin.2)))

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}
variable (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
local notation "Y" => Boundary (wordDistance m) (1:G)
local notation "β" => boundaryAction m C hyp

theorem recentered_at_cut {Z:Type} [TopologicalSpace Z] [T2Space Z] [LocallyConnectedSpace Z]
    (α:G→*Z≃ₜZ) (q:Y→Z) (cont:Continuous q) (onto:Function.Surjective q) (equiv:∀g x,q (β g x)=α g (q x))
    (p a b:Y) (φ:Nat→Nat) (cut:¬IsPreconnected ({q p}:Set Z)ᶜ)
    (point:Tendsto (fun n=>β ((repr p).pt (φ n))⁻¹ p) atTop (𝓝 a))
    (away:∀x:Y,x≠p→Tendsto (fun n=>β ((repr p).pt (φ n))⁻¹ x) atTop (𝓝 b)):q a=q b:=by
  by_contra ne
  let f (n:Nat):Z≃ₜZ:=α ((repr p).pt (φ n))⁻¹
  have ap:Tendsto (fun n=>f n (q p)) atTop (𝓝 (q a)):=by
    simpa only [Function.comp_def,equiv,f] using (cont.tendsto a).comp point
  have bp (y:Z) (diff:y≠q p):Tendsto (fun n=>f n y) atTop (𝓝 (q b)):=by
    obtain ⟨x,rfl⟩:=onto y
    simpa only [Function.comp_def,equiv,f] using ((cont.tendsto b).comp (away x (fun eq=>diff (congrArg q eq))))
  obtain ⟨K,cl,connected,inside,out⟩:=aposyndetic_of_locally_connected ne
  exact cut (conical_uncut_of_connected_side (q p) (q a) (q b) f ap bp K cl connected out inside)

include C hyp in
theorem rational_quotient_has_large_fiber [ConnectedSpace Y] [Nontrivial (RationalQuot Y)]:
    ∃z:RationalQuot Y,IsConnected (rationalProjection ⁻¹' {z}) ∧ (rationalProjection ⁻¹' {z}).Nontrivial:=by
  let _ : CompactSpace Y:=compact_boundary m C hyp
  let _ : T2Space Y:=hausdorff_boundary m C hyp
  let _ : T2Space (RationalQuot Y):=rational_quotient_hausdorff
  let _ : LocallyConnectedSpace (RationalQuot Y):=rational_quotient_locally_connected
  obtain ⟨x,y,ne⟩:=exists_pair_ne (RationalQuot Y)
  obtain ⟨p,A,_,_⟩:=rational_separates ne
  obtain ⟨a,b,φ,ab,_,ap,bp⟩:=conical_recenter m C hyp p
  have collapsed:=recentered_at_cut m C hyp (rationalAction β) rationalProjection continuous_quotient_mk' Quotient.mk_surjective
    (fun _ _=>rfl) p a b φ A.puncture_disconnected ap bp
  exact ⟨rationalProjection a,rational_fiber a ▸ rational_class_connected a,⟨a,rfl,b,collapsed.symm,ab⟩⟩

#print axioms recentered_at_cut
#print axioms rational_quotient_has_large_fiber
end WellNestedWordProblem.Geometry.RayBoundary

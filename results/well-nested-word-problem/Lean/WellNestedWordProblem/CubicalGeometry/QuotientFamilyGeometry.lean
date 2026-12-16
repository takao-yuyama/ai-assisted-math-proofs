import WellNestedWordProblem.CubicalGeometry.FillingStrictHeight
import WellNestedWordProblem.CubicalGeometry.FillingImageQuasiconvex
import WellNestedWordProblem.CubicalGeometry.InducedCofinalPresentations

/-! The decrease in intersection height can be iterated with the same
marking witnessing ordinary four-point hyperbolicity and quasiconvexity
of every image subgroup. Both constants are uniform in the filling. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.Walls.CubicalCenter WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
attribute [local instance] Electric.Combing.toGroup
variable {G T I : Type} [GroupLaw G] [Fintype I] {ev:T→G} {H:I→Subgroup G} [DecidableEq (Coset H)]

theorem uniform_convexity {J:Type} [Fintype J] (m:Marking ev) (P:J→Subgroup G)
    (qc:∀j,∃q,IsQuasiconvex m (P j) q) : ∃Q,∀j,IsQuasiconvex m (P j) Q := by
  classical
  choose q close using qc
  refine ⟨Finset.univ.sup q,?_⟩
  intro i a h₀ h₁ j hj
  obtain ⟨z,mem,near⟩:=close i a h₀ h₁ j hj
  exact ⟨z,mem,near.trans (Finset.le_sup (f:=q) (Finset.mem_univ i))⟩

def MarkedFamilyQuotient (H:I→Subgroup G) (A:Subgroup G) [A.Normal] (δ R:Nat) : Prop :=
  let _ : GroupLaw (G ⧸ A):=WNPlane.projectInstance
  letI:=Electric.Combing.toGroup (G ⧸ A)
  ∃π:G→*(G ⧸ A),(∀g,π g=QuotientGroup.mk g) ∧
  ∃(U:Type) (value:U→G ⧸ A) (v:Marking value),Rips.FourPoint (wordDistance v) δ ∧
    ∀i,IsQuasiconvex v ((H i).map π) R

theorem quotient_family_geometry (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (qc:∀i,∃Q,IsQuasiconvex m (H i) Q) (F:Family H) :
    ∃d δ R:Nat,∀{K:(i:I)→Subgroup (H i)} {bad:(c:F.configs)→Finset (setwise G c.val)}
    (f:Filling F K bad),Deep m (fun c=>(f.N c).toSubgroup) d → MarkedFamilyQuotient H f.kernel δ R := by
  classical
  let P (c:F.configs):=setwise G c.val
  obtain ⟨Q,pc⟩:=uniform_convexity m P (fun c=>setwise_convex m C hyp H qc c.val)
  obtain ⟨S,hc⟩:=uniform_convexity m H qc
  have am (c b:F.configs) (g:G) (live:Infinite (P c⊓(P b).map (MulAut.conj g).toMonoidHom : Subgroup G)) :
      c=b ∧ g∈P c:=by
    obtain ⟨eq,mem⟩:=F.almost_malnormal c.val c.property b.val b.property g live
    exact ⟨Subtype.ext eq.symm,mem⟩
  obtain ⟨b,δ,hyper⟩:=quotient_hyperbolic C Q hyp pc am
  obtain ⟨s,R,convex⟩:=image_quasiconvex C Q S hyp pc hc am
  refine ⟨max b s,δ,R,?_⟩
  intro K bad f deep
  let π:=QuotientGroup.mk' f.kernel
  let _ : GroupLaw (G ⧸ f.kernel):=WNPlane.projectInstance
  let N (c:F.configs):=(f.N c).toSubgroup
  have ker : π.ker=Subgroup.normalClosure (relations P N):=by
    rw [QuotientGroup.ker_mk']
    apply congrArg Subgroup.normalClosure
    ext x
    exact ⟨fun ⟨c,h,mem,e⟩=>⟨c,⟨h,mem⟩,e⟩,fun ⟨c,h,e⟩=>⟨c,h.val,h.property,e⟩⟩
  have ok (c) (i:I) (x:G) (live:Infinite (P c⊓(H i).map (MulAut.conj x⁻¹).toMonoidHom : Subgroup G))
      (n:P c) (hn:n∈N c) : x*n.val*x⁻¹∈H i:=by
    obtain ⟨h,_,eq⟩:=f.incident c i x⁻¹ live n hn
    have eq' : h.val=x*n.val*x⁻¹:=by simpa using eq
    exact eq' ▸ h.property
  let v:=imageMarking m P π (QuotientGroup.mk'_surjective _) f.finite_peripheral
  exact ⟨π,fun _=>rfl,_,_,v,hyper (fun c=>(f.N c).isNormal') (deep.mono (Nat.le_max_left ..)) π ker v,
    convex (fun c=>(f.N c).isNormal') (deep.mono (Nat.le_max_right ..)) π ker ok v⟩

#print axioms quotient_family_geometry
end WellNestedWordProblem.CubicalGeometry.Depth

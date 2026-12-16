import WNGeometryDendronBranches
import Mathlib.Topology.Sequences

/-! A homeomorphism converging in both time directions to a single
fixed point does not preserve any direction there. Two comparable
rooted branches would trap one of the two half-orbits. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open Set Filter Topology
variable {X:Type} [TopologicalSpace X] [T2Space X] [ConnectedSpace X] [LocallyConnectedSpace X]

private theorem branch_image {u:X} (A:RootedBranch u) (f:X≃ₜX):
    f '' A.region=punctureSide (f A.tip) (f A.seam):=by
  change f '' connectedComponentIn ({A.seam}:Set X)ᶜ A.tip=connectedComponentIn ({f A.seam}:Set X)ᶜ (f A.tip)
  rw [f.image_connectedComponentIn A.distinct,f.image_compl,image_singleton]

private def branchTranslate {u:X} (A:RootedBranch u) (f:X≃ₜX) (fix:f u=u):RootedBranch u where
  tip:=f A.tip
  seam:=f A.seam
  distinct:=f.injective.ne A.distinct
  outside:=by
    rw [←branch_image,←f.image_closure];rintro ⟨v,h,e⟩;exact A.outside (f.injective (e.trans fix.symm) ▸ h)

theorem parabolic_moves_branch
    (split:∀x y:X,x≠y→∃(p:X)(A:SingletonCut p),x∈A.rightᶜ ∧ y∈A.leftᶜ)
    (f:X≃ₜX) (u w:X) (fix:f u=u) (wu:w≠u)
    (forward:Tendsto (fun n:Nat=>(f^n) w) atTop (𝓝 u))
    (back:Tendsto (fun n:Nat=>(f⁻¹^n) w) atTop (𝓝 u)):f w∉punctureSide w u:=by
  intro yes
  obtain ⟨A,aw,afw⟩:=same_component_branch split wu yes
  let B:=branchTranslate A f fix
  have image:f '' A.region=B.region:=branch_image A f
  have hit:(A.region∩B.region).Nonempty:=⟨f w,afw,image ▸ mem_image_of_mem f aw⟩
  have trap (k:X≃ₜX) (into:∀v∈A.region,k v∈A.region)
      (toward:Tendsto (fun n:Nat=>(k^n) w) atTop (𝓝 u)):False:=by
    have remains (n:Nat):(k^n) w∈A.region:=by
      induction n with
      | zero => simpa using aw
      | succ n ih => rw [pow_succ',Homeomorph.mul_apply];exact into _ ih
    exact A.outside (isClosed_closure.mem_of_tendsto toward (Eventually.of_forall (fun n=>subset_closure (remains n))))
  rcases A.comparable B hit with l|r
  · apply trap f⁻¹ _ back
    intro v av
    obtain ⟨t,at_,same⟩:v∈f '' A.region:=image ▸ l av
    rw [←same,Homeomorph.inv_apply,f.symm_apply_apply];exact at_
  · exact trap f (fun v av=>r (image ▸ mem_image_of_mem f av)) forward

#print axioms parabolic_moves_branch
end WellNestedWordProblem.Geometry.RayBoundary

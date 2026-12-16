import WNGeometryFiniteFiberOrbits
import WNGeometryQuasiconvexLimitSet

/-! Every nondegenerate connected fibre of an equivariant quotient is
the closure of the conical limit set of its actual stabilizer. If that
stabilizer is finitely generated, the grammar makes it quasiconvex and
the closure may be omitted. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open Set
variable {Z H:Type} [TopologicalSpace Z] [Group H]

def fiberStabilizer (α:H→*Z≃ₜZ) (z:Z):Subgroup H where
  carrier:={g | α g z=z}
  one_mem':=by simp
  mul_mem':=by intro a b ha hb;change α (a*b) z=z;rw [map_mul,Homeomorph.mul_apply,show α b z=z from hb];exact ha
  inv_mem':=by intro a ha;change α a⁻¹ z=z;rw [map_inv,Homeomorph.inv_apply];exact (α a).symm_apply_eq.mpr ha.symm

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.Relative WellNestedWordProblem.Geometry.Electric WellNestedWordProblem.Geometry.Itineraries WellNestedWordProblem.Geometry.Layers WellNestedWordProblem.Geometry.ElectricAdmissible
attribute [local instance] Electric.Combing.toGroup
variable {G T J I:Type} [GroupLaw G] {ev:T→G} {A:Axes G J I}
variable (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
local notation "Y" => Boundary (wordDistance m) (1:G)
local notation "β" => boundaryAction m C hyp

theorem connected_fiber_limit_closure [T1Space Z] (P:Presentation A) (sound:SoundReps A P)
    (big:Powers.BigPowers A.gen) (wp:WellNestedMCFG.IsWellNestedMCFL {w | MullerSchupp.GrammarDifferences.read ev w=1})
    {a b k K:Nat} (law:MarkedPolygonLaw (MullerSchupp.Layers.Edge ev) (metric m P) a b k K)
    (α:G→*Z≃ₜZ) (q:Y→Z) (cont:Continuous q) (equiv:∀g x,q (β g x)=α g (q x))
    (z:Z) (connected:IsConnected (q ⁻¹' {z})) (large:(q ⁻¹' {z}).Nontrivial):
    closure (limitSet m (fiberStabilizer α z))=q ⁻¹' {z}:=by
  let _ : T2Space Y:=hausdorff_boundary m C hyp
  let _ : CompactSpace Y:=compact_boundary m C hyp
  let F:=q ⁻¹' {z};let H:=fiberStabilizer α z
  have fc:IsClosed F:=isClosed_singleton.preimage cont
  have size:=large
  obtain ⟨r,rz,s,sz,rs⟩:=size
  have orbit:{w:Y | ∃h∈H,w=β h r ∨ w=β h s}⊆F:=by
    rintro w ⟨h,hh,e|e⟩
    · change q w=z;rw [e,equiv,show q r=z from rz];exact hh
    · change q w=z;rw [e,equiv,show q s=z from sz];exact hh
  refine Subset.antisymm (closure_minimal ((limit_subset_two_orbits m C hyp H rs).trans (closure_minimal orbit fc)) fc) ?_
  let D:={p:Y | PeripheralRay m P (repr p).pt}
  obtain ⟨⟨B,blocked⟩,embedded,C₀,hyp₀⟩:=OrdinaryHyperbolicity.marked_grammar_geometry m P sound big wp law
  let _ : TotallySeparatedSpace (Dᶜ:Set Y):=nonperipheral_totally_separated m P sound big embedded C₀ hyp₀ B blocked
  have dense:=poles_dense_in_continuum D F (totallyDisconnectedSpace_subtype_iff.mp inferInstance) fc connected large
  have bridge (u:F) (up:u.val∈D):u.val∈limitSet m H:=by
    obtain ⟨g,j,R,near⟩:=up
    obtain ⟨sign,shadow⟩:=peripheral_shadows m P big (repr u.val) g j R near
    let d:=axisGenerator g (A.gen (A.base j)) sign
    obtain ⟨di,dp,df⟩:=tracks_axis_generator m C hyp u.val g (A.gen (A.base j)) sign (axis_injective big j) shadow
    have dh:d∈H:=by
      change α d z=z
      rw [←show q u.val=z from u.2,←equiv,show β d u.val=u.val from df]
    let L:=Subgroup.zpowers d
    have fg:L.FG:=⟨{d},by simp [L,Subgroup.zpowers_eq_closure]⟩
    obtain ⟨Q,qc⟩:=WellNestedWordProblem.Classification.locally_quasiconvex m wp L fg
    obtain ⟨N,track⟩:=pole_in_limit m C hyp L Q qc (Subgroup.mem_zpowers d) di dp
    refine ⟨N,fun n=>?_⟩
    obtain ⟨v,vl,near⟩:=track n
    exact ⟨v,Subgroup.zpowers_le.mpr dh vl,near⟩
  intro x xf
  have near:=dense (⟨x,xf⟩:F)
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image] at near
  apply closure_mono _ near
  rintro _ ⟨u,up,rfl⟩;exact bridge u up

theorem connected_fiber_limit_of_fg [T1Space Z] (P:Presentation A) (sound:SoundReps A P)
    (big:Powers.BigPowers A.gen) (wp:WellNestedMCFG.IsWellNestedMCFL {w | MullerSchupp.GrammarDifferences.read ev w=1})
    {a b k K:Nat} (law:MarkedPolygonLaw (MullerSchupp.Layers.Edge ev) (metric m P) a b k K)
    (α:G→*Z≃ₜZ) (q:Y→Z) (cont:Continuous q) (equiv:∀g x,q (β g x)=α g (q x))
    (z:Z) (connected:IsConnected (q ⁻¹' {z})) (large:(q ⁻¹' {z}).Nontrivial) (fg:(fiberStabilizer α z).FG):
    limitSet m (fiberStabilizer α z)=q ⁻¹' {z}:=by
  have e:=connected_fiber_limit_closure m C hyp P sound big wp law α q cont equiv z connected large
  obtain ⟨Q,qc⟩:=WellNestedWordProblem.Classification.locally_quasiconvex m wp _ fg
  rwa [(closed_limit_set m C hyp _ Q qc).closure_eq] at e

#print axioms connected_fiber_limit_closure
#print axioms connected_fiber_limit_of_fg
end WellNestedWordProblem.Geometry.RayBoundary

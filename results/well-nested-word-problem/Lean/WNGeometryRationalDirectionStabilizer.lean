import WNGeometryParabolicBranches
import WNGeometryRationalCutStabilizers

/-! In a nondegenerate fibre the stabilizer acts on the directions
at its image with finite stabilizers, without requiring it to be
finitely generated. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open Set Filter Topology
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}
variable (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
local notation "Y" => Boundary (wordDistance m) (1:G)
local notation "β" => boundaryAction m C hyp

private theorem powers_tend {h:G} {r s:Y} (hi:Function.Injective (fun i:ℤ=>h^i))
    (hp:Shadows m (repr r) (fun n=>h^n)) (hn:Shadows m (repr s) (fun n=>h⁻¹^n))
    (v:Y) (vs:v≠s):Tendsto (fun n:Nat=>β (h^n) v) atTop (𝓝 r):=by
  let _ : T2Space Y:=hausdorff_boundary m C hyp
  apply tendsto_nhds.mpr
  intro U op ru
  obtain ⟨N,val⟩:=north_south m C hyp r s hi hp hn U {v}ᶜ op ru isClosed_singleton.isOpen_compl vs.symm
  exact eventually_atTop.mpr ⟨N,fun n le=>val n le v (fun t=>t rfl)⟩

variable [conn:ConnectedSpace (Boundary (wordDistance m) (1:G))]
include C hyp conn
local notation "π" => (@rationalProjection Y _ _)
local notation "γ" => rationalAction β

theorem rational_direction_torsion (wp:WellNestedMCFG.IsWellNestedMCFL {w | MullerSchupp.GrammarDifferences.read ev w=1})
    (z w:RationalQuot Y) (wz:w≠z) (large:(π ⁻¹' {z}).Nontrivial) {h:G} (fix:γ h z=z)
    (hold:γ h w∈punctureSide w z):IsOfFinOrder h:=by
  classical
  let _ : T2Space Y:=hausdorff_boundary m C hyp
  let _ : CompactSpace Y:=compact_boundary m C hyp
  let _ : T2Space (RationalQuot Y):=rational_quotient_hausdorff
  let _ : LocallyConnectedSpace (RationalQuot Y):=rational_quotient_locally_connected
  by_contra nt
  have hi:Function.Injective (fun i:ℤ=>h^i):=injective_zpow_iff_not_isOfFinOrder.mpr nt
  obtain ⟨r,s,_,hp,hn⟩:=exists_power_poles m C hyp wp h hi
  obtain ⟨rz,sz⟩:=nondegenerate_fixed_fiber m C hyp γ π continuous_quotient_mk' (fun _ _=>rfl) hi hp hn fix large
  obtain ⟨v,vw⟩:=Quotient.exists_rep w
  have vs:v≠s:=fun eq=>wz (vw.symm.trans ((congrArg π eq).trans sz))
  have vr:v≠r:=fun eq=>wz (vw.symm.trans ((congrArg π eq).trans rz))
  have eq (d:G) (t:Y):π (β d t)=γ d (π t):=rfl
  have positive:Tendsto (fun n:Nat=>((γ h)^n) w) atTop (𝓝 z):=by
    have mapped:=(continuous_quotient_mk' (s:=rationalCutSetoid Y)).tendsto r |>.comp (powers_tend m C hyp hi hp hn v vs)
    change Tendsto (fun n:Nat=>π (β (h^n) v)) atTop (𝓝 (π r)) at mapped
    simp_rw [eq] at mapped
    simpa only [map_pow,show π v=w from vw,rz] using mapped
  have rev:Function.Injective (fun i:ℤ=>h⁻¹^i):=by intro i j e;exact hi (by simpa using e)
  have negative:Tendsto (fun n:Nat=>((γ h)⁻¹^n) w) atTop (𝓝 z):=by
    have mapped:=(continuous_quotient_mk' (s:=rationalCutSetoid Y)).tendsto s |>.comp
      (powers_tend m C hyp rev hn (by simpa only [inv_inv] using hp) v vr)
    change Tendsto (fun n:Nat=>π (β (h⁻¹^n) v)) atTop (𝓝 (π s)) at mapped
    simp_rw [eq] at mapped
    simpa only [map_pow,map_inv,show π v=w from vw,sz] using mapped
  apply parabolic_moves_branch _ (γ h) z w fix wz positive negative hold
  intro x y ne
  obtain ⟨p,A,hx,hy⟩:=rational_separates ne;exact ⟨π p,A,hx,hy⟩

theorem rational_direction_finite (wp:WellNestedMCFG.IsWellNestedMCFL {w | MullerSchupp.GrammarDifferences.read ev w=1})
    (z w:RationalQuot Y) (wz:w≠z) (cut:¬IsPreconnected ({z}:Set _)ᶜ):
    Finite (fiberStabilizer γ z⊓boundaryStab γ (punctureSide w z):Subgroup G):=by
  let _ : T2Space Y:=hausdorff_boundary m C hyp
  let _ : CompactSpace Y:=compact_boundary m C hyp
  let _ : T2Space (RationalQuot Y):=rational_quotient_hausdorff
  let _ : LocallyConnectedSpace (RationalQuot Y):=rational_quotient_locally_connected
  by_cases large:(π ⁻¹' {z}).Nontrivial
  · apply finite_periodic_subgroup m C hyp wp
    intro h mem
    apply rational_direction_torsion m C hyp wp z w wz large mem.1
    have eq:γ h '' punctureSide w z=punctureSide w z:=mem.2
    exact eq ▸ (mem_image_of_mem (γ h) (show w∈punctureSide w z from mem_connectedComponentIn wz))
  · let _ : Finite (fiberStabilizer γ z):=small_cut_fiber_finite m C hyp wp γ π continuous_quotient_mk'
      Quotient.mk_surjective (fun _ _=>rfl) z cut (not_nontrivial_iff.mp large)
    exact Finite.of_injective (Subgroup.inclusion (inf_le_left (a:=fiberStabilizer γ z) (b:=boundaryStab γ (punctureSide w z))))
      (Subgroup.inclusion_injective _)

#print axioms rational_direction_torsion
#print axioms rational_direction_finite
end WellNestedWordProblem.Geometry.RayBoundary

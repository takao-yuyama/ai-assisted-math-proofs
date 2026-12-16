import WNGeometryQuasiconvexLimitSet

/-! Translates of two fixed boundary points uniformly track every
group element at its ordinary radius. A subgroup with two limit points
therefore has a uniform visual selection within its own limit set. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open Set WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.Walls.Product
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}
variable (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
local notation "X" => Boundary (wordDistance m) (1:G)
local notation "α" => boundaryAction m C hyp

theorem two_visual (a b:X) (ab:a≠b):
    ∃R:Nat,∀g:G,∃w∈({a,b}:Set X),(wordDistance m).d g ((repr (α g w)).pt ((wordDistance m).d 1 g))≤R:=by
  let O:=wordDistance m
  have unb:Unbounded m:=fun n=>⟨(repr a).pt n,((repr a).rad n).ge⟩
  obtain ⟨k,rare⟩:=two_separate m C hyp a b ab
  let F:=2*(k+2*C)+2*(4*C)+4*C+2*C
  refine ⟨2*F+6*C,fun g=>?_⟩
  let D:=O.d 1 g
  by_cases far:F≤D
  · obtain ⟨z,front⟩:=visual m C hyp unb g
    obtain ⟨s,back⟩:=visual m C hyp unb g⁻¹
    have inv:O.d 1 g⁻¹=D:=by dsimp only [D]; rw [←O.symm g 1]; simpa using (translated m g 1 g⁻¹).symm
    change O.d g⁻¹ ((repr s).pt (O.d 1 g⁻¹))≤4*C at back
    rw [inv] at back
    let j:=D-F
    have jd:j≤D:=Nat.sub_le ..; have restore:D-j=F:=by dsimp [j]; omega
    have close (w:X) (no:¬Close s w k):O.d g ((repr (α g w)).pt D)≤2*F+6*C:=by
      have step:=direction_after_translation m C hyp z s w g j k (4*C) (4*C) (by rw [O.symm]; exact front) back
        (by change _≤D; dsimp only [j,F] at *; omega) no
      have near:=synchronized C hyp (repr z) (repr (α g w)) j step
      have e1:=O.triangle g ((repr z).pt D) ((repr z).pt j)
      rw [O.symm ((repr z).pt D), (repr z).iso _ _ jd,restore] at e1
      have e2:=O.triangle g ((repr z).pt j) ((repr (α g w)).pt j)
      have e3:=O.triangle g ((repr (α g w)).pt j) ((repr (α g w)).pt D)
      rw [(repr (α g w)).iso _ _ jd,restore] at e3
      change O.d g ((repr z).pt D)≤4*C at front
      change O.d ((repr z).pt j) ((repr (α g w)).pt j)≤2*C at near
      omega
    rcases rare s with n|n
    · exact ⟨a,by simp,close a n⟩
    · exact ⟨b,by simp,close b n⟩
  · refine ⟨a,by simp,?_⟩
    have d:=O.triangle g 1 ((repr (α g a)).pt D); rw [O.symm g 1,(repr (α g a)).rad D] at d
    change O.d g _≤D+D at d; exact d.trans (by omega)

include hyp in
theorem visual_inside_subgroup (H:Subgroup G) (a b:X) (ab:a≠b) (aa:a∈limitSet m H) (bb:b∈limitSet m H):
    ∃R:Nat,∀g∈H,∃y∈limitSet m H,(wordDistance m).d g ((repr y).pt ((wordDistance m).d 1 g))≤R:=by
  obtain ⟨R,v⟩:=two_visual m C hyp a b ab
  refine ⟨R,fun g hg=>?_⟩
  obtain ⟨w,hw,near⟩:=v g
  refine ⟨α g w,translate_limit_points m C hyp H g hg ?_,near⟩
  exact (show w=a ∨ w=b from hw).elim (fun e=>e.symm ▸ aa) (fun e=>e.symm ▸ bb)

#print axioms visual_inside_subgroup
end WellNestedWordProblem.Geometry.RayBoundary

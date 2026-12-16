import WNSurfaceGraphCoveredStars
import WNSurfaceGraphCoverCollapse
namespace WellNestedWordProblem.SurfaceGraph.Schreier
open WellNestedWordProblem.BassSerre MullerSchupp.GroupTree WellNestedWordProblem.SurfaceGraph.Polygon
attribute [local instance] WNPlane.projectInstance
variable {X Q G U J:Type} [Group Q] [Finite Q] [Group G] {t:Rooted U}
variable (π:FreeGroup X→*Q) (T:Tree π) (root:T.tree.root=1)
variable (f:FreeGroup X→*G) (a:Action G U t) (W:J→Word X) (loc:J→U)

noncomputable def conjugator (q:Boundary π W) := path π T (baseSheet q.2)
noncomputable def coveredNeighbor (q:Boundary π W) := a.act (f (conjugator π T W q)) (loc q.1)
noncomputable def coveredWord (q:Boundary π W) := collapse π T (lifted π W q)
noncomputable def coveredMap := f.comp (π.ker.subtype.comp (basis π T root).toMonoidHom)

theorem no_fold_cover
    (noFold:∀j k x,a.act (f x) (loc j)=loc k → j=k ∧ x∈Subgroup.zpowers (value FreeGroup.of (W k)))
    (q s:Boundary π W) (x:FreeGroup (Name π T))
    (hit:a.act (coveredMap π T root f x) (coveredNeighbor π T f a W loc q)=coveredNeighbor π T f a W loc s) :
    q=s ∧ x∈Subgroup.zpowers (value FreeGroup.of (coveredWord π T W s)) := by
  let rr:=fun j=>value FreeGroup.of (W j)
  have reps (v:Boundary π W): π (conjugator π T W v)=v.2.out := by
    simpa only [conjugator,path_image π T root,baseSheet,inv_inv]
  have pair:=covered_stars π f a rr loc (conjugator π T W) reps noFold q s ((basis π T root) x) hit
  obtain ⟨n,hn⟩:=pair.2
  refine ⟨pair.1,n,?_⟩
  apply (basis π T root).injective
  apply Subtype.ext
  change ((basis π T root) ((value FreeGroup.of (coveredWord π T W s))^n)).val=_
  rw [map_zpow,Subgroup.coe_zpow]
  rw [show ((basis π T root) (value FreeGroup.of (coveredWord π T W s))).val=elevation π rr (conjugator π T W) s
    from orbit_value π T root (W s.1) s.2]
  exact hn

theorem covered_once (once:Function.Bijective (letterAt W)) :
    Function.Bijective (letterAt (coveredWord π T W)) :=
  collapsed_bijective π T _ (lifted_bijective π W once)

#print axioms no_fold_cover
end WellNestedWordProblem.SurfaceGraph.Schreier

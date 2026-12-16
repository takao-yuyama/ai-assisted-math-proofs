import WNGeometryOutsideLimitSet
import Mathlib.Topology.GDelta.Basic

/-! On a connected nondegenerate word-metric boundary, every
infinite-index quasiconvex subgroup has nowhere-dense limit set. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open Set WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.Walls.Product
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}
variable (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
local notation "X" => Boundary (wordDistance m) (1:G)
local notation "α" => boundaryAction m C hyp

include hyp in
theorem index_of_full_limit (H:Subgroup G) (Q:Nat) (qc:IsQuasiconvex m H Q) [Nonempty X]
    (full:limitSet m H=univ):H.FiniteIndex:=by
  classical
  let O:=wordDistance m
  let r:=repr (Classical.choice (inferInstance : Nonempty X) : X)
  have unb:Unbounded m:=fun n=>⟨r.pt n,(r.rad n).ge⟩
  have near (g:G):∃h∈H,O.d g h≤4*C+(2*C+Q):=by
    obtain ⟨z,close⟩:=visual m C hyp unb g
    obtain ⟨B,track⟩:z∈limitSet m H:=full.symm ▸ mem_univ z
    obtain ⟨h,hh,almost⟩:=uniform_limit_tracking m C hyp H Q qc z B (fun t=>⟨t,le_rfl,track t⟩) (O.d 1 g)
    exact ⟨h,hh,(O.triangle _ ((repr z).pt (O.d 1 g)) _).trans (Nat.add_le_add close almost)⟩
  let finite:=(MullerSchupp.Treewidth.finiteBall m 1 (4*C+(2*C+Q))).toFinset
  let co (x:G):G⧸H:=QuotientGroup.mk x
  have cover:univ⊆co '' (finite:Set G):=by
    intro v _; let g:=v.out
    obtain ⟨h,hh,nearby⟩:=near g⁻¹
    have ball:O.d 1 (g*h)≤4*C+(2*C+Q):=by
      have eq:=translated m g g⁻¹ h; simpa only [mul_inv_cancel] using eq.le.trans nearby
    have mem:g*h∈finite:=List.mem_toFinset.mpr (MullerSchupp.Treewidth.contains_ball m 1 _ _ ball)
    refine ⟨g*h,mem,?_⟩; change ((g*h:G):G⧸H)=v
    exact (QuotientGroup.eq.mpr (by simpa using H.inv_mem hh) : ((g*h:G):G⧸H)=(g:G⧸H)).trans (QuotientGroup.out_eq' v)
  apply Subgroup.finiteIndex_iff_finite_quotient.mpr
  exact Set.finite_univ_iff.mp ((finite.finite_toSet.image co).subset cover)

include hyp in
theorem empty_interior_limit (H:Subgroup G) (Q:Nat) (qc:IsQuasiconvex m H Q)
    [ConnectedSpace X] [Nontrivial X] (idx:¬H.FiniteIndex):Dense (limitSet m H)ᶜ:=by
  classical
  let _ : T2Space X:=hausdorff_boundary m C hyp
  let S:=limitSet m H
  have closed:IsClosed S:=closed_limit_set m C hyp H Q qc
  obtain ⟨a,ah⟩:∃a:X,a∉S:=by
    by_contra! full
    exact idx (index_of_full_limit m C hyp H Q qc (eq_univ_iff_forall.mpr full))
  obtain ⟨b,bh,ab⟩:∃b:X,b∉S ∧ a≠b:=by
    by_contra! only
    have single:Sᶜ={a}:=by
      ext z; constructor
      · exact fun hz=>(only z hz).symm
      · exact fun e=>(show z=a from e).symm ▸ ah
    have cl:IsClopen ({a}:Set X):=⟨isClosed_singleton,single ▸ closed.isOpen_compl⟩
    obtain ⟨w,wa⟩:=exists_ne a
    exact wa (show w∈({a}:Set X) from (cl.eq_univ (singleton_nonempty a)).symm ▸ mem_univ w)
  have keep (h:G) (hh:h∈H) (y:X) (hy:y∉S):α h y∉S:=by
    intro enters; apply hy
    have back:=translate_limit_points m C hyp H h⁻¹ (H.inv_mem hh) enters
    rw [map_inv] at back; change (α h).symm (α h y)∈S at back; simpa using back
  have orbit:{z:X | ∃h∈H,z=α h a ∨ z=α h b}⊆Sᶜ:=by
    rintro z ⟨h,hh,e|e⟩
    · exact e.symm ▸ keep h hh a ah
    · exact e.symm ▸ keep h hh b bh
  intro x; by_cases inside:x∈S
  · exact closure_mono orbit (limit_subset_two_orbits m C hyp H ab inside)
  · exact subset_closure inside

include hyp in
theorem proper_limit_cuts (H:Subgroup G) (Q:Nat) (qc:IsQuasiconvex m H Q)
    [ConnectedSpace X] {p q:X} (ne:p≠q) (cut:¬IsPreconnected ({p,q}:Set X)ᶜ)
    (both:({p,q}:Set X)⊆limitSet m H) (idx:¬H.FiniteIndex):¬IsPreconnected (limitSet m H)ᶜ:=by
  classical
  let _ : Nontrivial X:=⟨⟨p,q,ne⟩⟩
  let _ : T2Space X:=hausdorff_boundary m C hyp
  let Y:=({p,q}:Set X)ᶜ; let S:=(limitSet m H)ᶜ
  have dense:Dense S:=empty_interior_limit m C hyp H Q qc idx
  have denseY:Y⊆closure S:=fun x _=>dense x
  have sub:S⊆Y:=compl_subset_compl.mpr both
  intro con
  exact cut (con.subset_closure sub denseY)

#print axioms empty_interior_limit
#print axioms proper_limit_cuts
end WellNestedWordProblem.Geometry.RayBoundary

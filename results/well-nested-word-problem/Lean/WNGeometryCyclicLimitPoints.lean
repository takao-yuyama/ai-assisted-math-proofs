import WNGeometrySubgroupVisual
import WNGeometryTransverseBalls
import WNGeometryOppositePole

/-! Infinite quasiconvex cyclic subgroups have two distinct limit
points. The assertion uses the actual word metric and signed powers. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open Set WellNestedWordProblem.Geometry.Quasiconvex
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}
variable (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
local notation "X" => Boundary (wordDistance m) (1:G)

theorem limit_mono {H K:Subgroup G} (inc:H≤K):limitSet m H⊆limitSet m K:=by
  rintro p ⟨B,track⟩; exact ⟨B,fun n=>by obtain ⟨h,hh,near⟩:=track n; exact ⟨h,inc hh,near⟩⟩

include hyp in
theorem two_cyclic_limit_points (a:G) (inj:Function.Injective (fun n:Int=>a^n)) (Q:Nat)
    (qc:IsQuasiconvex m (Subgroup.zpowers a) Q):∃p∈limitSet m (Subgroup.zpowers a),∃q∈limitSet m (Subgroup.zpowers a),p≠q:=by
  classical
  let O:=wordDistance m; let H:=Subgroup.zpowers a
  have escape (n:Nat):∃h∈H,n≤O.d 1 h:=by
    obtain ⟨N,far⟩:=powers_diverge m inj n
    exact ⟨a^N,H.pow_mem (Subgroup.mem_zpowers _) _,far _ le_rfl⟩
  choose v member far using escape
  choose arcs base last len using fun n=>OrdinaryHyperbolicity.geodesic m 1 (v n)
  obtain ⟨ray,start,iso,branch⟩:=Walls.radial_limit m arcs base (fun n=>(len n) ▸ far n)
  let r:Ray O (1:G):=⟨ray,start,iso⟩
  have near (i:Nat):∃e:Int,O.d (r.pt i) (1*a^e)≤Q:=by
    obtain ⟨n,_,hi,hit⟩:=branch i 0
    obtain ⟨h,hh,deep⟩:=qc (arcs n) ((base n) ▸ H.one_mem) ((last n) ▸ member n) i hi
    obtain ⟨e,rfl⟩:=Subgroup.mem_zpowers_iff.mp hh
    exact ⟨e,by change O.d (ray i) _≤Q; rwa [one_mul,←hit]⟩
  choose e ex using near
  obtain ⟨b,shadow⟩:=near_one_axis m r 1 a inj e Q ex
  let p:=point r
  obtain ⟨W,tracked⟩:=shadow
  have d:∀i,O.d ((repr p).pt i) (r.pt i)≤2*C:=uniform_same C hyp _ _ (Quotient.exact (s:=equivalence O 1) (point_repr p))
  let c:=if b then a⁻¹ else a
  have chosen (n:Nat):axis 1 a b n=c^n:=by cases b <;> simp [axis,c,←zpow_natCast]
  have pos:Shadows m (repr p) (fun n=>c^n):=by
    refine ⟨2*C+W,fun n=>?_⟩; obtain ⟨i,h⟩:=tracked n
    refine ⟨i,(O.triangle _ (r.pt i) _).trans (Nat.add_le_add (d i) ?_)⟩
    change O.d (r.pt i) (c^n)≤W; rw [←chosen]; exact h
  have ci:Function.Injective (fun z:Int=>c^z):=by
    cases b
    · exact inj
    · change Function.Injective (fun z:Int=>a⁻¹^z); intro i j h; exact inj (by simpa using h)
  have ch:c∈H:=by cases b <;> simp [c,H]
  obtain ⟨q,ne,neg⟩:=opposite_endpoint m C hyp p ci pos
  have rev:Function.Injective (fun z:Int=>c⁻¹^z):=by intro i j e; exact ci (by simpa using e)
  exact ⟨p,pole_in_limit m C hyp H Q qc ch ci pos,q,pole_in_limit m C hyp H Q qc (H.inv_mem ch) rev neg,ne.symm⟩

#print axioms two_cyclic_limit_points
end WellNestedWordProblem.Geometry.RayBoundary

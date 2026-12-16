import WNGeometryDensePoles
import WNGeometryCrossingTranslation

/-! The extrinsic limit set of a quasiconvex subgroup is closed. It is
also the closure of the subgroup orbit of any two distinct limit points. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open Set WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.Walls.Product
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}
variable (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
local notation "X" => Boundary (wordDistance m) (1:G)
local notation "α" => boundaryAction m C hyp

def limitSet (H:Subgroup G):Set X:={p | ∃B:Nat,∀n:Nat,∃h∈H,(wordDistance m).d ((repr p).pt n) h≤B}

include hyp in
theorem uniform_limit_tracking (H:Subgroup G) (Q:Nat) (qc:IsQuasiconvex m H Q) (p:X) (B:Nat)
    (hit:∀t:Nat,∃j≥t,∃h∈H,(wordDistance m).d ((repr p).pt j) h≤B) :
    ∀n,∃h∈H,(wordDistance m).d ((repr p).pt n) h≤2*C+Q:=by
  let O:=wordDistance m; let r:=repr p
  intro n
  obtain ⟨j,far,h,hh,close⟩:=hit (n+B)
  obtain ⟨a,first,last,len⟩:=OrdinaryHyperbolicity.geodesic m 1 h
  have tri:=O.triangle 1 h (r.pt j)
  rw [r.rad,O.symm h (r.pt j)] at tri
  change O.d (r.pt j) h≤B at close
  change a.n=O.d 1 h at len
  have nf:n≤a.n:=by omega
  have cmp:=fellow hyp (r.seg j) a (r.start.trans first.symm) n (by change n≤j; omega) nf (by
    change 2*n+O.d (r.pt j) (a.v a.n)≤j+a.n
    change a.v a.n=h at last; rw [last]; omega)
  obtain ⟨v,hv,near⟩:=qc a (first.symm ▸ H.one_mem) (last.symm ▸ hh) n nf
  refine ⟨v,hv,(O.triangle _ (a.v n) _).trans (Nat.add_le_add cmp near)⟩

include hyp in
theorem closed_limit_set (H:Subgroup G) (Q:Nat) (qc:IsQuasiconvex m H Q):IsClosed (limitSet m H):=by
  classical
  apply closure_subset_iff_isClosed.mp
  intro z hz
  refine ⟨2*C+(2*C+Q),fun n=>?_⟩
  obtain ⟨p,close,mem⟩:=mem_closure_iff_nhds.mp hz _ (cone_nhds C hyp z n)
  obtain ⟨B,track⟩:=mem
  have almost:=synchronized C hyp (repr z) (repr p) n close
  obtain ⟨v,hv,vnear⟩:=uniform_limit_tracking m C hyp H Q qc p B (fun t=>⟨t,le_rfl,track t⟩) n
  exact ⟨v,hv,((wordDistance m).triangle _ ((repr p).pt n) _).trans (Nat.add_le_add almost vnear)⟩

theorem translate_limit_points (H:Subgroup G) (u:G) (hu:u∈H) {p:X} (inside:p∈limitSet m H):
    α u p∈limitSet m H:=by
  obtain ⟨B,track⟩:=inside
  let O:=wordDistance m
  refine ⟨3*O.d 1 u+3*C+B,fun n=>?_⟩
  obtain ⟨h,hh,near⟩:=track n
  have later:O.d (u*(repr p).pt n) (u*h)≤B:=by rw [translated]; exact near
  exact ⟨u*h,H.mul_mem hu hh,(O.triangle _ (u*(repr p).pt n) _).trans (Nat.add_le_add (moved_track m C hyp u p n) later)⟩

include hyp in
theorem pole_in_limit (H:Subgroup G) (Q:Nat) (qc:IsQuasiconvex m H Q) {c:G} (hc:c∈H) {p:X}
    (ci:Function.Injective (fun z:Int=>c^z)) (cp:Shadows m (repr p) (fun n=>c^n)):p∈limitSet m H:=by
  obtain ⟨B,near⟩:=shadow_at_radius m (repr p) _ cp
  refine ⟨2*C+Q,uniform_limit_tracking m C hyp H Q qc p B ?_⟩
  intro t
  obtain ⟨n,far⟩:=powers_diverge m ci t
  exact ⟨_,far n le_rfl,c^n,H.pow_mem hc _,near n⟩

theorem limit_subset_two_orbits (H:Subgroup G) {a b:X} (ab:a≠b):
    limitSet m H ⊆ closure {z:X | ∃h∈H,z=α h a ∨ z=α h b}:=by
  let O:=wordDistance m
  rintro z ⟨B,track⟩; apply mem_closure_iff.mpr
  intro U op here; obtain ⟨j,ball⟩:=op z here
  obtain ⟨k,rare⟩:=two_separate m C hyp a b ab
  let L:=j+2*(k+2*C)+2*(4*C)+2*B+2*C+B
  let r:=repr z
  obtain ⟨g,hg,near⟩:=track L
  let D:=O.d 1 g
  change O.d (r.pt L) g≤B at near
  have lo:=O.triangle 1 g (r.pt L); rw [r.rad,O.symm g (r.pt L)] at lo
  have up:=O.triangle 1 (r.pt L) g; rw [r.rad] at up
  change L≤D+_ at lo; change D≤L+_ at up
  have pos:O.d (r.pt D) g≤2*B:=by
    have δ:O.d (r.pt D) (r.pt L)≤B:=by
      rcases le_total D L with dl|ld
      · rw [r.iso _ _ dl]; omega
      · rw [O.symm,r.iso _ _ ld]; omega
    exact (O.triangle _ (r.pt L) _).trans (by omega)
  have unb:Unbounded m:=fun n=>⟨r.pt n,(r.rad n).ge⟩
  obtain ⟨s,back⟩:=visual m C hyp unb g⁻¹
  have inv:O.d 1 g⁻¹=D:=by dsimp only [D]; rw [←O.symm g 1]; simpa using (translated m g 1 g⁻¹).symm
  have neg:O.d g⁻¹ ((repr s).pt D)≤4*C:=by rwa [←inv]
  have enough:L≤D+B:=lo.trans (Nat.add_le_add_left near _)
  have moves (w:X) (no:¬Close s w k):α g w∈U:=ball _
    (direction_after_translation m C hyp z s w g j k (2*B) (4*C) pos neg (by change _≤D; dsimp only [L] at enough; omega) no)
  rcases rare s with h|h
  · exact ⟨_,moves a h,g,hg,Or.inl rfl⟩
  · exact ⟨_,moves b h,g,hg,Or.inr rfl⟩

theorem two_point_limit (H:Subgroup G) (Q:Nat) (qc:IsQuasiconvex m H Q) {a b:X} (ab:a≠b)
    (aa:a∈limitSet m H) (bb:b∈limitSet m H) :
    closure {z:X | ∃h∈H,z=α h a ∨ z=α h b}=limitSet m H:=by
  apply Subset.antisymm
  · apply closure_minimal _ (closed_limit_set m C hyp H Q qc)
    rintro z ⟨h,hh,eq|eq⟩
    · exact eq.symm ▸ translate_limit_points m C hyp H h hh aa
    · exact eq.symm ▸ translate_limit_points m C hyp H h hh bb
  · exact limit_subset_two_orbits m C hyp H ab

#print axioms two_point_limit
#print axioms pole_in_limit
end WellNestedWordProblem.Geometry.RayBoundary

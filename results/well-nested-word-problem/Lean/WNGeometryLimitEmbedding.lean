import WNGeometryCoarseRayTracking
import WNGeometryQuasiconvexLimitSet

/-! The actual boundary of a group with a linearly undistorted orbit
map is homeomorphic to the ambient set of rays tracking that orbit. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex Set
open MullerSchupp.CenterGeometry (Marking)
open MullerSchupp.GroupComparisons (GroupLaw)
attribute [local instance] Electric.Combing.toGroup
variable {G J T U:Type} [GroupLaw G] [GroupLaw J] {ev:T→G} {gen:U→J}

theorem target_unique {V W:Type} {D:Distance V} {O:Distance W} {f:V→W} (ctrl:MetricControl D O f)
    {o:V} {w:W} (base:f o=w) (C:Nat) (hyp:Rips.FourPoint O C) (r:Ray D o) (x y:Boundary O w) (R S:Nat)
    (left:∀i,∃j,O.d (f (r.pt i)) ((repr x).pt j)≤R) (right:∀i,∃j,O.d (f (r.pt i)) ((repr y).pt j)≤S):x=y:=by
  have compare (a:Boundary O w) (i j d n:Nat) (near:O.d (f (r.pt i)) ((repr a).pt j)≤d)
      (big:ctrl.lower*(n+d+1)< i):n≤j:=by
    have h:=O.triangle w ((repr a).pt j) (f (r.pt i));rw [(repr a).rad,O.symm ((repr a).pt j) _] at h
    have l:=ctrl.undistorted o (r.pt i);rw [base,r.rad] at l
    by_contra! less
    exact (not_le_of_gt big) (l.trans (Nat.mul_le_mul_left _ (by omega)))
  have same:Same (repr x) (repr y):=by
    refine ⟨2*C,same_of_arbitrarily_close C hyp (repr x) (repr y) (R+S) ?_⟩
    intro n
    let i:=ctrl.lower*(n+R+S+1)+1
    obtain ⟨j,near⟩:=left i;obtain ⟨k,far⟩:=right i
    have u:=Nat.mul_le_mul_left ctrl.lower (show n+R+1≤n+R+S+1 by omega)
    have v:=Nat.mul_le_mul_left ctrl.lower (show n+S+1≤n+R+S+1 by omega)
    refine ⟨j,k,compare x i j R n near (by dsimp [i];omega),compare y i k S n far (by dsimp [i];omega),?_⟩
    have h:=O.triangle ((repr x).pt j) (f (r.pt i)) ((repr y).pt k)
    rw [O.symm ((repr x).pt j) (f (r.pt i))] at h
    exact h.trans (Nat.add_le_add near far)
  exact (point_repr x).symm.trans ((Quotient.sound (s:=equivalence O w) same).trans (point_repr y))

theorem preimage_ray (m:Marking ev) (n:Marking gen) (C K:Nat) (hg:Rips.FourPoint (wordDistance m) C)
    (hj:Rips.FourPoint (wordDistance n) K) {f:J→G} (ctrl:MetricControl (wordDistance n) (wordDistance m) f)
    (base:f 1=1) (R:Nat) (cor:ArcCorrespondence (wordDistance n) (wordDistance m) f R)
    (z:Boundary (wordDistance m) (1:G)) (B:Nat) (near:∀i,∃a:J,(wordDistance m).d ((repr z).pt i) (f a)≤B):
    ∃p:Boundary (wordDistance n) (1:J),∃S:Nat,∀i,∃j,(wordDistance m).d (f ((repr p).pt i)) ((repr z).pt j)≤S:=by
  classical
  let D:=wordDistance n;let O:=wordDistance m
  let t (l:Nat):=ctrl.upper*l+B+1
  choose v hit using fun l=>near (t l)
  choose a start finish len using fun l=>OrdinaryHyperbolicity.geodesic n (1:J) (v l)
  have long (l:Nat):l≤(a l).n:=by
    have u:=ctrl.lipschitz 1 (v l);rw [base,←len l] at u
    have h:=O.triangle 1 (f (v l)) ((repr z).pt (t l))
    rw [(repr z).rad,O.symm (f (v l)) ((repr z).pt (t l))] at h
    by_contra! short
    have bad:=Nat.mul_le_mul_left ctrl.upper short.le
    have d:=hit l
    change O.d ((repr z).pt (t l)) (f (v l))≤B at d
    dsimp only [t,O] at h d u;omega
  obtain ⟨r,approach⟩:=radial_fellow_prefix n K hj a start long
  let p:=point r
  have eq:Same (repr p) r:=Quotient.exact (s:=equivalence D 1) (point_repr p)
  have unif:=uniform_same K hj (repr p) r eq
  refine ⟨p,ctrl.upper*(2*K)+ctrl.upper*(2*K)+R+(3*B+C),?_⟩
  intro i
  obtain ⟨l,_,ai,holt⟩:=approach i 0
  obtain ⟨b,bo,bv,_⟩:=OrdinaryHyperbolicity.geodesic m (1:G) (f (v l))
  have link:=cor (a l) b (((congrArg f (start l)).trans base).trans bo.symm) ((congrArg f (finish l)).trans bv.symm)
  obtain ⟨j,bj,h⟩:=link.1 i ai
  obtain ⟨k,_,q⟩:=close_arcs C hg b ((repr z).seg (t l)) B
    (by rw [bo];change O.d 1 ((repr z).pt 0)≤B;rw [(repr z).start,O.refl];omega)
    (by rw [bv]; change O.d (f (v l)) ((repr z).pt (t l))≤B;rw [O.symm];exact hit l) j bj
  have past:O.d (f (r.pt i)) (f ((a l).v i))≤ctrl.upper*(2*K):=by
    apply (ctrl.lipschitz _ _).trans;apply Nat.mul_le_mul_left;rw [D.symm];exact holt i le_rfl
  have rep':=(ctrl.lipschitz _ _).trans (Nat.mul_le_mul_left _ (unif i))
  refine ⟨k,?_⟩
  have l1:=O.triangle (f ((repr p).pt i)) (f (r.pt i)) ((repr z).pt k)
  have l2:=O.triangle (f (r.pt i)) (f ((a l).v i)) ((repr z).pt k)
  have l3:=O.triangle (f ((a l).v i)) (b.v j) ((repr z).pt k)
  change O.d (b.v j) ((repr z).pt k)≤3*B+C at q
  dsimp only [O] at *;omega

def orbitLimit (m:Marking ev) (f:J→G):Set (Boundary (wordDistance m) (1:G)):=
  {z | ∃B:Nat,∀i,∃a:J,(wordDistance m).d ((repr z).pt i) (f a)≤B}

theorem boundary_orbit_homeomorph (m:Marking ev) (n:Marking gen) (C K:Nat) (hg:Rips.FourPoint (wordDistance m) C)
    (hj:Rips.FourPoint (wordDistance n) K) {f:J→G} (ctrl:MetricControl (wordDistance n) (wordDistance m) f)
    (base:f 1=1):Nonempty ((Boundary (wordDistance n) (1:J))≃ₜ(orbitLimit m f)):=by
  classical
  let _:=compact_boundary n K hj
  let _:=hausdorff_boundary m C hg
  obtain ⟨R,cor⟩:=coarse_arc_correspondence ctrl C hg
  choose F paired using fun p:Boundary (wordDistance n) (1:J)=>image_ray m C hg ctrl base R cor (repr p)
  obtain ⟨cont,inj⟩:=continuous_matching_map ctrl base K C hj hg F paired
  have eq:range F=orbitLimit m f:=by
    refine Subset.antisymm ?_ ?_
    · rintro z ⟨p,rfl⟩
      refine ⟨R+2*C+2*C,?_⟩;intro j;obtain ⟨i,near⟩:=(paired p).2 j
      exact ⟨(repr p).pt i,((wordDistance m).symm ..).le.trans near⟩
    · rintro z ⟨B,near⟩
      obtain ⟨p,S,hit⟩:=preimage_ray m n C K hg hj ctrl base R cor z B near
      exact ⟨p,target_unique ctrl base C hg (repr p) (F p) z _ S (paired p).1 hit⟩
  exact ⟨(cont.isClosedEmbedding inj).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr eq)⟩

#print axioms boundary_orbit_homeomorph
end WellNestedWordProblem.Geometry.RayBoundary

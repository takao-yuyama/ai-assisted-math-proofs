import WNGeometryBoundaryFellowMap
import WNGeometryRadialLimit
import WellNestedWordProblem.MalnormalSpecialQuotients.QuasigeodesicTracking

namespace WellNestedWordProblem.Geometry.RayBoundary
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
open MullerSchupp.CenterGeometry (Marking)
open MullerSchupp.GroupComparisons (GroupLaw)
attribute [local instance] Electric.Combing.toGroup
variable {V W:Type} {D:Distance V} {O:Distance W} {f:V→W}

def ArcCorrespondence (D:Distance V) (O:Distance W) (f:V→W) (R:Nat):Prop:=
  ∀(a:Arc D) (b:Arc O),f a.first=b.first→f a.last=b.last→
    (∀i≤a.n,∃j≤b.n,O.d (f (a.v i)) (b.v j)≤R) ∧
    ∀j≤b.n,∃i≤a.n,O.d (f (a.v i)) (b.v j)≤R

theorem coarse_arc_correspondence (ctrl:MetricControl D O f) (C:Nat) (hyp:Rips.FourPoint O C):
    ∃R:Nat,ArcCorrespondence D O f R:=by
  obtain ⟨R,go⟩:=WellNestedWordProblem.MalnormalSpecialQuotients.Tracking.tracks C ctrl.upper ctrl.lower hyp
  obtain ⟨S,back⟩:=WellNestedWordProblem.MalnormalSpecialQuotients.Tracking.geodesic_tracks C ctrl.upper ctrl.lower hyp
  refine ⟨max R S,?_⟩
  intro a b first last
  let p:WellNestedWordProblem.MalnormalSpecialQuotients.Tracking.QuasiPath O ctrl.upper ctrl.lower:={
    n:=a.n
    v:=fun i=>f (a.v i)
    step:=by intro i hi; simpa only [a.iso i (i+1) (by omega) hi,Nat.add_sub_cancel_left,Nat.mul_one] using ctrl.lipschitz (a.v i) (a.v (i+1))
    parameter:=by intro i j ij valid; exact a.iso i j ij valid ▸ ctrl.undistorted (a.v i) (a.v j) }
  constructor
  · intro i hi;obtain ⟨j,hj,h⟩:=go p b first.symm last.symm i hi
    exact ⟨j,hj,h.trans (Nat.le_max_left ..)⟩
  · intro j hj;obtain ⟨i,hi,h⟩:=back p b first.symm last.symm j hj
    exact ⟨i,hi,(O.symm _ _).le.trans (h.trans (Nat.le_max_right ..))⟩

variable {G T:Type} [GroupLaw G] {ev:T→G}

theorem radial_fellow_prefix (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (b:Nat→Arc (wordDistance m)) (start:∀n,(b n).first=1) (long:∀n,n≤(b n).n):
    ∃r:Ray (wordDistance m) (1:G),∀t N,∃n,N≤n ∧ t≤(b n).n ∧
      ∀j≤t,(wordDistance m).d ((b n).v j) (r.pt j)≤2*C:=by
  let O:=wordDistance m
  obtain ⟨u,z,geo,coords⟩:=Walls.radial_limit m b start long
  let r:Ray O (1:G):=⟨u,z,geo⟩
  refine ⟨r,?_⟩;intro t N
  obtain ⟨n,after,bt,eq⟩:=coords t N
  refine ⟨n,after,bt,?_⟩;intro j jt
  exact fellow hyp ((b n).pre t bt) (r.seg t) ((start n).trans r.start.symm) j jt jt (by
    change 2*j+O.d ((b n).v t) (u t)≤t+t;rw [eq,O.refl];omega)

theorem image_ray (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    {f:V→G} (ctrl:MetricControl D (wordDistance m) f) {o:V} (base:f o=1)
    (R:Nat) (fellowship:ArcCorrespondence D (wordDistance m) f R) (r:Ray D o):
    ∃z:Boundary (wordDistance m) (1:G),RayMatch f (R+2*C+2*C) r (repr z):=by
  classical
  let O:=wordDistance m
  let idx (n:Nat):=n+ctrl.lower*n+1
  choose b hb end_ size using fun n=>OrdinaryHyperbolicity.geodesic m (1:G) (f (r.pt (idx n)))
  have long (n:Nat):n≤(b n).n:=by
    by_contra! short
    have low:=ctrl.undistorted o (r.pt (idx n))
    rw [base,r.rad,←size n] at low
    have h:=Nat.mul_le_mul_left ctrl.lower (show (b n).n+1≤n by omega)
    dsimp [idx] at low;omega
  have tr (n:Nat):=(fellowship (r.seg (idx n)) (b n) ((congrArg f r.start).trans (base.trans (hb n).symm)) (end_ n).symm)
  obtain ⟨s,prefix'⟩:=radial_fellow_prefix m C hyp b hb long
  let z:=point s
  have same:Same (repr z) s:=Quotient.exact (s:=equivalence O 1) (point_repr z)
  have unif:=uniform_same C hyp (repr z) s same
  refine ⟨z,?_,?_⟩
  · intro i
    let t:=ctrl.upper*i+R
    obtain ⟨n,after,_,pref⟩:=prefix' t i
    have valid:i≤ idx n:=by dsimp [idx];omega
    obtain ⟨j,hj,near⟩:=(tr n).1 i valid
    have upper:O.d 1 (f (r.pt i))≤ctrl.upper*i:=by simpa only [base,r.rad] using ctrl.lipschitz o (r.pt i)
    have bound:j≤t:=by
      have l:=(b n).from_first j hj;rw [hb n] at l
      have h:=O.triangle 1 (f (r.pt i)) ((b n).v j)
      change O.d (f (r.pt i)) ((b n).v j)≤R at near
      dsimp [t];dsimp only [O] at *;omega
    refine ⟨j,?_⟩
    have a:=O.triangle (f (r.pt i)) ((b n).v j) (s.pt j)
    have b':=O.triangle (f (r.pt i)) (s.pt j) ((repr z).pt j)
    have close:=pref j bound;have final':=unif j
    rw [O.symm (s.pt j) ((repr z).pt j)] at b'
    change O.d (f (r.pt i)) ((b n).v j)≤R at near
    dsimp only [O] at *;omega
  · intro j
    obtain ⟨n,_,hi,pref⟩:=prefix' j 0
    obtain ⟨i,_,near⟩:=(tr n).2 j hi
    refine ⟨i,?_⟩
    have a:=O.triangle (f (r.pt i)) ((b n).v j) (s.pt j)
    have b':=O.triangle (f (r.pt i)) (s.pt j) ((repr z).pt j)
    have close:=pref j le_rfl;have final':=unif j
    rw [O.symm (s.pt j) ((repr z).pt j)] at b'
    change O.d (f (r.pt i)) ((b n).v j)≤R at near
    dsimp only [O] at *;omega

#print axioms image_ray
end WellNestedWordProblem.Geometry.RayBoundary

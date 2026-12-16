import WNGeometryBoundaryCompact
import WNGeometryQuasiconvexTransport

/-! Quantitative ray comparison makes the map on actual Gromov
boundaries continuous and injective. The parameters of the two rays
can run at different speeds. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.SequenceBoundary Set
variable {V W:Type} {D:Distance V} {O:Distance W} {o:V} {w:W} {f:V→W}

structure MetricControl (D:Distance V) (O:Distance W) (f:V→W) where
  upper:Nat
  lower:Nat
  lipschitz:∀x y,O.d (f x) (f y)≤upper*D.d x y
  undistorted:∀x y,D.d x y≤lower*(O.d (f x) (f y)+1)

def RayMatch (f:V→W) (R:Nat) (r:Ray D o) (s:Ray O w):Prop:=
  (∀i,∃j,O.d (f (r.pt i)) (s.pt j)≤R) ∧ ∀j,∃i,O.d (f (r.pt i)) (s.pt j)≤R

private theorem far_source (ctrl:MetricControl D O f) (base:f o=w) {r:Ray D o} {s:Ray O w}
    {i j R:Nat} (h:O.d (f (r.pt i)) (s.pt j)≤R):j≤ctrl.upper*i+R:=by
  have l:=ctrl.lipschitz o (r.pt i);rw [base,r.rad] at l
  have t:=O.triangle w (f (r.pt i)) (s.pt j);rw [s.rad] at t
  omega

private theorem far_target (ctrl:MetricControl D O f) (base:f o=w) {r:Ray D o} {s:Ray O w}
    {i j R:Nat} (h:O.d (f (r.pt i)) (s.pt j)≤R):i≤ctrl.lower*(j+R+1):=by
  have high:=O.triangle w (s.pt j) (f (r.pt i));rw [s.rad,O.symm (s.pt j) _] at high
  have l:=ctrl.undistorted o (r.pt i);rw [base,r.rad] at l
  exact l.trans (Nat.mul_le_mul_left _ (by omega))

theorem matching_source_unique (ctrl:MetricControl D O f) (base:f o=w) (C:Nat) (hyp:Rips.FourPoint D C)
    {r r':Ray D o} {s:Ray O w} {R:Nat} (m:RayMatch f R r s) (m':RayMatch f R r' s):Same r r':=by
  refine ⟨2*C,same_of_arbitrarily_close C hyp r r' (ctrl.lower*(2*R+1)) ?_⟩
  intro n;let t:=ctrl.upper*n+R+1
  obtain ⟨i,hi⟩:=m.2 t;obtain ⟨j,hj⟩:=m'.2 t
  have lower {v:Ray D o} {k:Nat} (near:O.d (f (v.pt k)) (s.pt t)≤R):n≤k:=by
    by_contra! less
    have bad:=far_source ctrl base near
    have le:=Nat.mul_le_mul_left ctrl.upper less.le
    dsimp [t] at bad;omega
  have bnd:O.d (f (r.pt i)) (f (r'.pt j))≤2*R:=by
    have h:=O.triangle (f (r.pt i)) (s.pt t) (f (r'.pt j));rw [O.symm (s.pt t) _] at h;omega
  exact ⟨i,j,lower hi,lower hj,(ctrl.undistorted _ _).trans (Nat.mul_le_mul_left _ (by omega))⟩

theorem matching_targets_close (ctrl:MetricControl D O f) (base:f o=w) (C K:Nat)
    (hx:Rips.FourPoint D C) (hy:Rips.FourPoint O K) {R:Nat}
    (p q:Boundary D o) (x y:Boundary O w) (mp:RayMatch f R (repr p) (repr x))
    (mq:RayMatch f R (repr q) (repr y)) (k:Nat):
    Close p q (ctrl.lower*((k+2*K+(R+ctrl.upper*(2*C)+R))+R+1)+1) → Close x y k:=by
  let d:=R+ctrl.upper*(2*C)+R
  let T:=k+2*K
  let S:=T+d
  let n:=ctrl.lower*(S+R+1)+1
  intro same
  have left:=synchronized C hx (repr p) (repr q) n same
  obtain ⟨i,pi⟩:=mp.1 n;obtain ⟨j,qj⟩:=mq.1 n
  have rad {a:Ray D o} {b:Ray O w} {i:Nat} (near:O.d (f (a.pt n)) (b.pt i)≤R):S≤ i:=by
    by_contra! less
    have bad:=far_target ctrl base near
    have le:=Nat.mul_le_mul_left ctrl.lower (show i+R+1≤S+R+1 by omega)
    dsimp [n] at bad;omega
  have l:=rad pi;have r:=rad qj
  have bridge:O.d ((repr x).pt i) ((repr y).pt j)≤d:=by
    have mid:=(ctrl.lipschitz _ _).trans (Nat.mul_le_mul_left _ left)
    have t:=O.triangle ((repr x).pt i) (f ((repr p).pt n)) ((repr y).pt j)
    have u:=O.triangle (f ((repr p).pt n)) (f ((repr q).pt n)) ((repr y).pt j)
    rw [O.symm ((repr x).pt i) (f ((repr p).pt n))] at t
    dsimp [d];omega
  have sync:=fellow hy ((repr x).seg i) ((repr y).seg j) ((repr x).start.trans (repr y).start.symm) T
    (by change T≤ i;dsimp [S] at l;omega) (by change T≤j;dsimp [S] at r;omega)
    (by change 2*T+O.d ((repr x).pt i) ((repr y).pt j)≤ i+j;dsimp [S] at l r;omega)
  exact checkpoint (repr x) (repr y) T (2*K) k sync le_rfl

theorem continuous_matching_map (ctrl:MetricControl D O f) (base:f o=w) (C K:Nat)
    (hx:Rips.FourPoint D C) (hy:Rips.FourPoint O K) {R:Nat} (F:Boundary D o→Boundary O w)
    (matchAt:∀p,RayMatch f R (repr p) (repr (F p))):Continuous F ∧ Function.Injective F:=by
  constructor
  · apply continuous_def.mpr;intro S op p hp
    obtain ⟨k,within⟩:=op (F p) hp
    let d:=R+ctrl.upper*(2*C)+R
    let n:=ctrl.lower*((k+2*K+d)+R+1)+1
    refine ⟨n,fun q close=>within (F q) ?_⟩
    -- The radius in the proof depends only on the tracking constants.
    exact (matching_targets_close ctrl base C K hx hy p q (F p) (F q) (matchAt p) (matchAt q) k) close
  · intro p q same
    have eq:Same (repr p) (repr q):=matching_source_unique ctrl base C hx (matchAt p) (same.symm ▸ matchAt q)
    exact (point_repr p).symm.trans ((Quotient.sound (s:=equivalence D o) eq).trans (point_repr q))

#print axioms continuous_matching_map
end WellNestedWordProblem.Geometry.RayBoundary

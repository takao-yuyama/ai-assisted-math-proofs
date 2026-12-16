import WellNestedWordProblem.MalnormalSpecialQuotients.BoundaryLinks
import WellNestedWordProblem.MalnormalSpecialQuotients.PeripheralCrossings

/-! Deep red spans in a chain are close to the protected
peripheral carrier whenever the two prescribed black endpoints
are close to it. The first and last red arcs can be arbitrarily
far from those endpoints. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.BrokenGeodesic WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex
variable {V:Type} {D:Distance V} {C Q M n:Nat}

theorem anchored_span (c:Corridor D C Q M n) (geo:Geodesic D) (hyp:Rips.FourPoint D C)
    (M0:2*(Q+4*C)≤M) (Y:Set V) (qc:SetConvex D Y Q) (B R:Nat)
    (width:∀i,i<n→∀x∈c.black i,∀y∈c.black (i+1),2*allowance C Q M+max B (3*C)<D.d x y)
    (x y:V) (src:x∈c.black 0) (dst:y∈c.black n)
    (left:x∈Superconvex.neighborhood D Y R) (right:y∈Superconvex.neighborhood D Y R)
    (i:Nat) (lo:R+8*C<2*i+1) (hi:2*i+2+R+8*C<2*n+1) (iSmall:i<n)
    (apart:OverlapBound D (c.red i) Y (Q+8*C) B):False:=by
  obtain ⟨l,r,chosen,segments⟩:=wide_links c geo hyp (max B (3*C)) (Nat.le_max_right ..) width
  let p (j:Nat):=(c.cross j).v (l j)
  let q (j:Nat):=(c.cross j).v (r j)
  let v:=interleave p q
  let k:=2*n-1
  let j:=n-1
  have nz:0<n:=by omega
  have pos:0<k:=by dsimp [k];omega
  have small:j<n:=by dsimp [j];omega
  have last_:j+1=n:=by dsimp [j];omega
  have ks:k=2*j+1:=by dsimp [j,k];omega
  have kp:k-1=2*j:=by omega
  have size:k+2=2*n+1:=by dsimp [k];omega
  have initial (a:Nat) (h:a<n) :D.d (c.cross a).first (p a)+D.d (p a) (q a)=D.d (c.cross a).first (q a):=by
    obtain ⟨lr,rr,_⟩:=chosen a h
    change D.d (c.cross a).first ((c.cross a).v (l a))+D.d ((c.cross a).v (l a)) ((c.cross a).v (r a))=_
    rw [(c.cross a).from_first _ (lr.le.trans rr),(c.cross a).iso _ _ lr.le rr,(c.cross a).from_first _ rr];omega
  have final_ (a:Nat) (h:a<n):D.d (c.cross a).last (q a)+D.d (q a) (p a)=D.d (c.cross a).last (p a):=by
    obtain ⟨lr,rr,_⟩:=chosen a h
    rw [D.symm (c.cross a).last (q a),D.symm (q a) (p a),D.symm (c.cross a).last (p a)]
    change D.d ((c.cross a).v (r a)) (c.cross a).last+D.d ((c.cross a).v (l a)) ((c.cross a).v (r a))=_
    rw [(c.cross a).to_last _ rr,(c.cross a).iso _ _ lr.le rr,(c.cross a).to_last _ (lr.le.trans rr)];omega
  have turnA:=boundary_corner geo C Q M hyp (c.black 0) (c.red 0) (c.black_convex 0 (Nat.zero_le _)) (c.red_convex 0 nz) M0
    x (c.cross 0).first (p 0) (q 0) src (c.start 0 nz) (c.inside 0 nz 0 (Nat.zero_le _))
      (c.inside 0 nz _ ((chosen 0 nz).1.le.trans (chosen 0 nz).2.1)) (chosen 0 nz).2.2.2.1 (initial 0 nz)
  have turnB:=boundary_corner geo C Q M hyp (c.black (j+1)) (c.red j) (c.black_convex (j+1) last_.le) (c.red_convex j small) M0
    y (c.cross j).last (q j) (p j) (last_.symm ▸ dst) (c.finish j small) (c.inside j small _ le_rfl)
      (c.inside j small _ (chosen j small).2.1) (chosen j small).2.2.2.2 (final_ j small)
  have first_:v 0=p 0:=at_even p q 0
  have next_:v 1=q 0:=at_odd p q 0
  have end_:v k=q j:=ks ▸ at_odd p q j
  have pre:v (k-1)=p j:=kp ▸ at_even p q j
  obtain ⟨turn,long⟩:=estimates p q C n segments
  obtain ⟨turns,length⟩:=extend v k C pos x y turn long
    (first_.symm ▸ turnA.1) (by rw [end_,D.symm];exact turnB.1)
    (by rw [first_,next_];exact turnA.2)
    (by rw [end_,pre,D.symm (p j) (q j),D.symm (q j) y,D.symm (p j) y,Nat.add_comm];exact turnB.2)
  let a:=ends v k x y
  have near (b:Nat) (cap:b≤k) (lft:R+8*C<b+1) (rgt:b+1+R+8*C<k+2):v b∈Superconvex.neighborhood D Y (Q+8*C):=by
    have h:=deep_vertex geo C Q hyp Y qc a (k+2) turns length R (b+1) left (by change ends v k x y (k+2)∈_;rw [last];exact right) lft rgt
    simpa only [a,inner v k x y b cap] using h
  have px:p i∈Superconvex.neighborhood D Y (Q+8*C):=by simpa only [v,at_even] using near (2*i) (by omega) lo (by omega)
  have qx:q i∈Superconvex.neighborhood D Y (Q+8*C):=by simpa only [v,at_odd] using near (2*i+1) (by omega) (by omega) (by omega)
  obtain ⟨lr,rr,span,_,_⟩:=chosen i iSmall
  have each (z:V) (hz:z∈c.red i):z∈Superconvex.neighborhood D (c.red i) (Q+8*C):=⟨z,hz,by rw [D.refl];omega⟩
  have limit:=apart (p i) ⟨each _ (c.inside i iSmall _ (lr.le.trans rr)),px⟩ (q i) ⟨each _ (c.inside i iSmall _ rr),qx⟩
  change D.d ((c.cross i).v (l i)) ((c.cross i).v (r i))≤B at limit
  rw [(c.cross i).iso _ _ lr.le rr] at limit;omega

#print axioms anchored_span
end WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts

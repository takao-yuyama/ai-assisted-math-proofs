import WellNestedWordProblem.MalnormalSpecialQuotients.AlternatingCorridor

/-! Every joining geodesic for a finite reduced chain of carriers
lies in their fixed neighbourhood, independently of the number
of pieces. A closed reduced chain would contradict linear
increase along its arbitrarily long repetitions. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.BrokenGeodesic
variable {V:Type} {D:Distance V}

theorem arc_near_mono {Y:Set V} {x y:V} {R S:Nat} (p:ArcNear D Y x y R) (h:R≤S):ArcNear D Y x y S:=by
  intro a a0 a1 i hi
  obtain ⟨z,hz,d⟩:=p a a0 a1 i hi
  exact ⟨z,hz,d.trans h⟩

theorem from_carrier {A Y:Set V} {x y:V} {Q:Nat} (src:x∈A) (dst:y∈A) (qc:SetConvex D A Q) (inc:A⊆Y):
    ArcNear D Y x y Q:=by
  intro a a0 a1 i hi
  obtain ⟨z,hz,d⟩:=qc a (a0 ▸ src) (a1 ▸ dst) i hi
  exact ⟨z,inc hz,d⟩

variable {C Q M n:Nat} (c:Corridor D C Q M n) (geo:Geodesic D) (hyp:Rips.FourPoint D C)
include geo hyp

theorem corridor_near (Y:Set V) (blacks:∀i,i≤n→c.black i⊆Y) (reds:∀i,i<n→c.red i⊆Y)
    (x y:V) (hx:x∈c.black 0) (hy:y∈c.black n):ArcNear D Y x y (Q+21*C):=by
  by_cases nz:0<n
  · obtain ⟨l,r,idx,segments⟩:=links c geo hyp
    let p (i:Nat):=(c.cross i).v (l i)
    let q (i:Nat):=(c.cross i).v (r i)
    let v:=interleave p q
    let k:=2*n-1
    have span (i:Nat) (hi:i<n):ArcNear D Y (p i) (q i) Q:=by
      obtain ⟨lr,valid⟩:=idx i hi
      exact from_carrier (c.inside i hi _ (lr.le.trans valid)) (c.inside i hi _ valid) (c.red_convex i hi) (reds i hi)
    have glue (i:Nat) (hi:i+1<n):ArcNear D Y (q i) (p (i+1)) (Q+4*C):=by
      let j:=i+1
      have vi:i<n:=by omega
      have vj:j<n:=hi
      let z:=(c.cross i).last
      let w:=(c.cross j).first
      have b:ArcNear D Y (q i) z Q:=from_carrier (c.inside i vi _ (idx i vi).2) (c.inside i vi _ (le_refl _)) (c.red_convex i vi) (reds i vi)
      have a:ArcNear D Y z w Q:=from_carrier (c.finish i vi) (c.start j vj) (c.black_convex j vj.le) (blacks j vj.le)
      have d:ArcNear D Y w (p j) Q:=from_carrier (c.inside j vj _ (Nat.zero_le _)) (c.inside j vj _ ((idx j vj).1.le.trans (idx j vj).2)) (c.red_convex j vj) (reds j vj)
      exact arc_near_mono (join_near geo C hyp Y (q i) w (p j) (Q+2*C) (join_near geo C hyp Y (q i) z w Q b a) (arc_near_mono d (by omega))) (by omega)
    obtain ⟨turn,long⟩:=estimates p q C n segments
    have gaps:Gaps D C v (fun _=>C) k:=fun i hi=>by have :=long i hi;change 3*C<D.d (v i) (v (i+1)) at this;change C+C+3*C<2*D.d (v i) (v (i+1));omega
    have near:ArcNear D Y (v 0) (v k) (Q+17*C):=by
      apply arc_near_mono (chain_near geo C hyp Y v k (3*C) (Q+4*C) (by dsimp [k];omega) ?_ ?_) (by omega)
      · intro i hi
        cases i with
        | zero=>rw [D.refl];omega
        | succ i=>have h:=interior_excess C hyp v (fun _=>C) k turn gaps i (by omega);omega
      · intro j hj
        let i:=j/2
        rcases Nat.mod_two_eq_zero_or_one j with even|odd
        · have e:j=2*i:=by dsimp [i];omega
          rw [e];simpa only [v,at_even,at_odd] using arc_near_mono (span i (by dsimp [k] at hj;omega)) (show Q≤Q+4*C by omega)
        · have e:j=2*i+1:=by dsimp [i];omega
          have f:j+1=2*(i+1):=by omega
          rw [f,e];simpa only [v,at_odd,at_even] using glue i (by dsimp [k] at hj;omega)
    let j:=n-1
    have jn:j<n:=by dsimp [j];omega
    have tail:j+1=n:=by dsimp [j];omega
    have left:ArcNear D Y x (v 0) (Q+2*C):=by
      change ArcNear D Y x (p 0) (Q+2*C)
      exact join_near geo C hyp Y x (c.cross 0).first (p 0) Q
        (from_carrier hx (c.start 0 nz) (c.black_convex 0 nz.le) (blacks 0 nz.le))
        (from_carrier (c.inside 0 nz _ (Nat.zero_le _)) (c.inside 0 nz _ ((idx 0 nz).1.le.trans (idx 0 nz).2)) (c.red_convex 0 nz) (reds 0 nz))
    have right:ArcNear D Y (v k) y (Q+2*C):=by
      have e:k=2*j+1:=by dsimp [k,j];omega
      rw [e]; change ArcNear D Y (interleave p q (2*j+1)) y _; rw [at_odd]
      exact join_near geo C hyp Y (q j) (c.cross j).last y Q
        (from_carrier (c.inside j jn _ (idx j jn).2) (c.inside j jn _ (le_refl _)) (c.red_convex j jn) (reds j jn))
        (from_carrier (Eq.mp (congrArg (fun z=>(c.cross j).last∈c.black z) tail) (c.finish j jn)) hy (c.black_convex n (le_refl _)) (blacks n (le_refl _)))
    have begin:=join_near geo C hyp Y x (v 0) (v k) (Q+17*C) (arc_near_mono left (by omega)) near
    exact arc_near_mono (join_near geo C hyp Y x (v k) y (Q+17*C+2*C) begin (arc_near_mono right (by omega))) (by omega)
  · have e:n=0:=by omega
    subst n
    exact arc_near_mono (from_carrier hx hy (c.black_convex 0 (le_refl _)) (blacks 0 (le_refl _))) (by omega)

theorem no_long_return (a:Arc D) (h0:c.cross 0=a) (h1:c.cross (n-1)=a) (nz:0<n):2*(n-1)≤a.n:=by
  obtain ⟨l,r,idx,seg⟩:=links c geo hyp
  let j:=n-1
  have jn:j<n:=by dsimp [j];omega
  have growth:=progress C n hyp (fun i=>(c.cross i).v (l i)) (fun i=>(c.cross i).v (r i)) seg (2*j)
    (by dsimp [j];omega)
  rw [at_even] at growth
  change 2*j≤D.d ((c.cross 0).v (l 0)) ((c.cross j).v (l j)) at growth
  change c.cross j=a at h1
  rw [h0,h1] at growth
  have valid0:l 0≤a.n:=h0 ▸ ((idx 0 nz).1.le.trans (idx 0 nz).2)
  have valid1:l j≤a.n:=h1 ▸ ((idx j jn).1.le.trans (idx j jn).2)
  rcases Nat.le_total (l 0) (l j) with ord|ord
  · rw [a.iso _ _ ord valid1] at growth;omega
  · rw [D.symm,a.iso _ _ ord valid0] at growth;omega

#print axioms corridor_near
#print axioms no_long_return
end WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts


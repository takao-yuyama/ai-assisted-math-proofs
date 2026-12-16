import WNGeometryDoubleCosets

/-! A long projection of a quasiconvex coset to a quasiconvex
subgroup has both endpoints at bounded distance from that coset.
All estimates refer to the ambient ordinary word metric. -/
namespace WellNestedWordProblem.Geometry.Transverse
open Set WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
variable {X:Type} {D:Distance X}

theorem nearest (S:Set X) (non:S.Nonempty) (x:X) : ∃p∈S,∀u∈S,D.d x p≤D.d x u := by
  classical
  obtain ⟨h,hh⟩:=non
  have ex:∃k:Nat,∃p∈S,D.d x p=k:=⟨_,h,hh,rfl⟩
  obtain ⟨p,mem,place⟩:=Nat.find_spec ex
  exact ⟨p,mem,fun u hu=>place ▸ Nat.find_min' ex ⟨u,hu,rfl⟩⟩

private theorem bound_leg (H:Set X) (Q W:Nat) (leg:Arc D) (j:Nat) (valid:j≤leg.n)
    (minimal:∀h∈H,D.d leg.last leg.first≤D.d leg.last h)
    (z:X) (near:D.d z (leg.v j)≤W) (inside:∃h∈H,D.d z h≤Q) :
    D.d leg.first z≤Q+2*W := by
  obtain ⟨h,hh,dh⟩:=inside
  have low:=minimal h hh; rw [D.symm leg.last leg.first,leg.endpoints] at low
  have l:=D.triangle leg.last (leg.v j) z
  rw [D.symm leg.last (leg.v j),leg.to_last j valid,D.symm (leg.v j) z] at l
  have r:=D.triangle leg.last z h
  have p:=D.triangle leg.first (leg.v j) z
  rw [leg.from_first j valid,D.symm (leg.v j) z] at p
  omega

theorem projected_near (geo:Geodesic D) (C:Nat) (hyp:Rips.FourPoint D C)
    (H S:Set X) (Q K:Nat) (hq:SetConvex D H Q) (sq:SetConvex D S K)
    (p q x y:X) (ph:p∈H) (qh:q∈H) (xs:x∈S) (ys:y∈S)
    (pn:∀h∈H,D.d x p≤D.d x h) (qn:∀h∈H,D.d y q≤D.d y h)
    (large:2*(Q+8*C+1)≤D.d p q) :
    ∃s∈S,D.d p s≤Q+12*C+K+1 := by
  let i:=Q+8*C+1
  obtain ⟨a,ap,aq,al⟩:=geo p q
  obtain ⟨l,lp,lx,_⟩:=geo p x
  obtain ⟨r,rq,ry,_⟩:=geo q y
  obtain ⟨b,bx,by',_⟩:=geo x y
  obtain ⟨d,dq,dx,_⟩:=geo q x
  have valid:i≤a.n:=by rw [al]; dsimp [i]; omega
  have inside:=hq a (ap ▸ ph) (aq ▸ qh) i valid
  have dp:D.d p (a.v i)=i:=by rw [←ap]; exact a.from_first i valid
  have de:D.d q (a.v i)=a.n-i:=by rw [D.symm,←aq]; exact a.to_last i valid
  rcases triangle_near C hyp a l d (ap.trans lp.symm) (aq.trans dq.symm) (lx.trans dx.symm) i valid with ⟨j,vj,near⟩|⟨j,vj,near⟩
  · have small:=bound_leg H Q (2*C) l j vj (lx ▸ lp ▸ pn) _ near inside
    rw [lp,dp] at small; dsimp [i] at small; omega
  rcases triangle_near C hyp d r b (dq.trans rq.symm) (dx.trans bx.symm) (ry.trans by'.symm) j vj with ⟨k,vk,kd⟩|⟨k,vk,kd⟩
  · have nr:D.d (a.v i) (r.v k)≤4*C:=by have tr:=D.triangle (a.v i) (d.v j) (r.v k); omega
    have small:=bound_leg H Q (4*C) r k vk (ry ▸ rq ▸ qn) _ nr inside
    rw [rq,de,al] at small; dsimp [i] at small; omega
  · obtain ⟨s,hs,dist⟩:=sq b (bx ▸ xs) (by' ▸ ys) k vk
    refine ⟨s,hs,?_⟩
    have first:=D.triangle p (a.v i) (d.v j)
    have second:=D.triangle p (d.v j) (b.v k)
    have third:=D.triangle p (b.v k) s
    have idef:i=Q+8*C+1:=rfl
    omega

#print axioms projected_near
end WellNestedWordProblem.Geometry.Transverse

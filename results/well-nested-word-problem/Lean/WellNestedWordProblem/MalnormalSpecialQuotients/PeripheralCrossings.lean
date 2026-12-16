import WellNestedWordProblem.MalnormalSpecialQuotients.DeepCorridor

/-! A reduced itinerary with arbitrarily many red crossings
cannot keep both ends a bounded distance from a peripheral
carrier. A middle red span would be longer than its entire
coarse intersection with that carrier. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.BrokenGeodesic WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex
variable {V:Type} {D:Distance V} {C Q M n:Nat}

theorem deep_span (c:Corridor D C Q M n) (geo:Geodesic D) (hyp:Rips.FourPoint D C)
    (Y:Set V) (qc:SetConvex D Y Q) (B R:Nat)
    (width:∀i,i<n→∀x∈c.black i,∀y∈c.black (i+1),2*allowance C Q M+max B (3*C)<D.d x y)
    (left:∀j≤(c.cross 0).n,(c.cross 0).v j∈Superconvex.neighborhood D Y R)
    (right:∀j≤(c.cross (n-1)).n,(c.cross (n-1)).v j∈Superconvex.neighborhood D Y R)
    (i:Nat) (lo:R+8*C<2*i) (hi:2*i+1+R+8*C<2*n-1)
    (apart:OverlapBound D (c.red i) Y (Q+8*C) B):False:=by
  obtain ⟨l,r,chosen,segments⟩:=wide_links c geo hyp (max B (3*C)) (Nat.le_max_right ..) width
  let p (j:Nat):=(c.cross j).v (l j)
  let q (j:Nat):=(c.cross j).v (r j)
  let v:=interleave p q
  let k:=2*n-1
  have jn:i<n:=by omega
  have nz:0<n:=by omega
  have jlast:n-1<n:=by omega
  have kform:k=2*(n-1)+1:=by dsimp [k];omega
  have tr:=estimates p q C n segments
  have src:v 0∈Superconvex.neighborhood D Y R:=left _ ((chosen 0 nz).1.le.trans (chosen 0 nz).2.1)
  have dst:v k∈Superconvex.neighborhood D Y R:=by
    rw [kform];change interleave p q (2*(n-1)+1)∈_;rw [at_odd]
    exact right _ (chosen (n-1) jlast).2.1
  have near (j:Nat) (n0:R+8*C<j) (n1:j+R+8*C<k):v j∈Superconvex.neighborhood D Y (Q+8*C):=
    deep_vertex geo C Q hyp Y qc v k tr.1 tr.2 R j src dst n0 n1
  have px:p i∈Superconvex.neighborhood D Y (Q+8*C):=by simpa only [v,at_even] using near (2*i) lo (by dsimp [k];omega)
  have qx:q i∈Superconvex.neighborhood D Y (Q+8*C):=by simpa only [v,at_odd] using near (2*i+1) (by omega) hi
  have each (x:V) (inside:x∈c.red i):x∈Superconvex.neighborhood D (c.red i) (Q+8*C):=⟨x,inside,by rw [D.refl];omega⟩
  obtain ⟨lr,bound,span,_,_⟩:=chosen i jn
  have small:=apart (p i) ⟨each _ (c.inside i jn _ (lr.le.trans bound)),px⟩
      (q i) ⟨each _ (c.inside i jn _ bound),qx⟩
  change D.d ((c.cross i).v (l i)) ((c.cross i).v (r i))≤B at small
  rw [(c.cross i).iso _ _ lr.le bound] at small
  omega

#print axioms deep_span
end WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts

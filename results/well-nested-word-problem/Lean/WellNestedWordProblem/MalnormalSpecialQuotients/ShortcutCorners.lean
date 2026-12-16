import WellNestedWordProblem.MalnormalSpecialQuotients.SuperconvexNeighborhood

/-! Cutting a red geodesic far from an intersecting black
carrier forces a large turn toward any other red carrier. Two
points on the initial segment would otherwise lie in the
uniformly bounded overlap of the two peripheral elevations. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex
variable {V:Type} {D:Distance V}

def OverlapBound (D:Distance V) (U V':Set V) (radius bound:Nat):Prop:=
  ∀p∈Superconvex.neighborhood D U radius∩Superconvex.neighborhood D V' radius,∀q∈Superconvex.neighborhood D U radius∩Superconvex.neighborhood D V' radius,D.d p q≤bound

theorem large_turn (geo:Geodesic D) (C Q E M:Nat) (hyp:Rips.FourPoint D C)
    (A U V':Set V) (ca:SetConvex D A Q) (cu:SetConvex D U Q) (cv:SetConvex D V' Q)
    (overlap:OverlapBound D U V' (Q+4*C) M) {x y p q:V}
    (ax:x∈A) (ux:x∈U) (ay:y∈A) (vy:y∈V') (vp:p∈V') (uq:q∈U)
    (far:∀s∈A,E+M+1+Q+4*C < D.d p s):
    D.d y q+2*E < D.d y p+D.d p q:=by
  by_contra! small
  obtain ⟨a,a0,a1,an⟩:=geo y p
  obtain ⟨b,b0,b1,bn⟩:=geo y q
  obtain ⟨c,c0,c1,_⟩:=geo y x
  obtain ⟨e,e0,e1,_⟩:=geo q x
  have long:=far y ay
  rw [D.symm p y,←an] at long
  have tri:=D.triangle y q p
  rw [D.symm q p,←an,←bn] at tri
  rw [←an,←bn] at small
  have sample (k:Nat) (left:E≤k) (right:k≤E+M+1):
      a.v (a.n-k)∈Superconvex.neighborhood D U (Q+4*C) ∩ Superconvex.neighborhood D V' (Q+4*C):=by
    let i:=a.n-k
    have ia:i≤a.n:=Nat.sub_le ..
    have ib:i≤b.n:=by dsimp [i]; omega
    have fellow_:=fellow hyp a b (a0.trans b0.symm) i ia ib
      (by rw [a1,b1]; dsimp [i]; omega)
    have location:D.d (a.v i) p=k:=by rw [←a1,a.to_last _ ia]; dsimp [i]; omega
    have pick (s:V) (h:D.d (a.v i) s≤Q+4*C):s∉A:=by
      intro hs
      have impossible:=far s hs
      have go:=D.triangle p (a.v i) s
      rw [D.symm p (a.v i),location] at go
      omega
    change a.v i∈Superconvex.neighborhood D U (Q+4*C) ∩ Superconvex.neighborhood D V' (Q+4*C)
    constructor
    · rcases triangle_near C hyp b c e (b0.trans c0.symm) (b1.trans e0.symm) (c1.trans e1.symm) i ib with ⟨j,hj,near⟩|⟨j,hj,near⟩
      · obtain ⟨s,hs,close⟩:=ca c (c0 ▸ ay) (c1 ▸ ax) j hj
        exact False.elim (pick s (by have :=D.triangle (a.v i) (b.v i) (c.v j); have :=D.triangle (a.v i) (c.v j) s; omega) hs)
      · obtain ⟨s,hs,close⟩:=cu e (e0 ▸ uq) (e1 ▸ ux) j hj
        exact ⟨s,hs,by have :=D.triangle (a.v i) (b.v i) (e.v j); have :=D.triangle (a.v i) (e.v j) s; omega⟩
    · obtain ⟨s,hs,close⟩:=cv a (a0 ▸ vy) (a1 ▸ vp) i ia
      exact ⟨s,hs,by omega⟩
  have bound:=overlap _ (sample (E+M+1) (by omega) (le_refl _)) _ (sample E (le_refl _) (by omega))
  rw [a.iso _ _ (by omega) (Nat.sub_le ..)] at bound
  omega

theorem shortcut_corner (geo:Geodesic D) (C Q E M:Nat) (hyp:Rips.FourPoint D C)
    (A U V':Set V) (ca:SetConvex D A Q) (cu:SetConvex D U Q) (cv:SetConvex D V' Q)
    (overlap:OverlapBound D U V' (Q+4*C) M) {x y p q r:V} (ax:x∈A) (ux:x∈U) (ay:y∈A) (vy:y∈V') (vp:p∈V') (uq:q∈U)
    (far:∀s∈A,E+M+1+Q+4*C < D.d p s) (large:C≤2*E) (straight:D.d y p+D.d p r=D.d y r):
    E<D.d p q ∧ D.d q p+D.d p r≤D.d q r+C:=by
  have bend:=large_turn geo C Q E M hyp A U V' ca cu cv overlap ax ux ay vy vp uq far
  have t:=D.triangle y q p
  have four:=hyp y r p q
  rw [D.symm q p] at t ⊢
  rw [←straight,D.symm r q] at four
  omega

#print axioms large_turn
#print axioms shortcut_corner
end WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts


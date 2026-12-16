import WellNestedWordProblem.CubicalGeometry.PolygonChords

/-! An explicit balanced logarithmic chord for a cyclic geodesic polygon.
Each of the two boundary intervals between the selected sides contains
at least one quarter of the side indices. -/
namespace WellNestedWordProblem.CubicalGeometry.Polygon
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore
variable {V : Type} {D : Distance V}

private theorem paired_blocks (geo : Geodesic D) (C : Nat) (hyp : Rips.FourPoint D C) (p : Nat → V)
    (s : Nat → Arc D) (fst : ∀i, (s i).first=p i) (lst : ∀i, (s i).last=p (i+1))
    (k l u r v : Nat) (hu : 0 < u) (hv : 0 < v) (lu : u ≤ 2^k) (lv : v ≤ 2^k)
    (a b : Arc D) (a0 : a.first=p l) (a1 : a.last=p (l+u))
    (b0 : b.first=p r) (b1 : b.last=p (r+v)) (M : Nat) (near : SidesNear a b M) :
    ∃ i, l ≤ i ∧ i < l+u ∧ ∃ j, r ≤ j ∧ j < r+v ∧ SidesNear (s i) (s j) (M+4*C*(k+1)) := by
  obtain ⟨x,hx,y,hy,close⟩ := near
  obtain ⟨i,li,ui,z,hz,lc⟩ := near_chain geo C hyp p s fst lst k l u hu lu a a0 a1 x hx
  obtain ⟨j,rj,vj,w,hw,rc⟩ := near_chain geo C hyp p s fst lst k r v hv lv b b0 b1 y hy
  have t := D.triangle ((s i).v z) (a.v x) (b.v y)
  rw [D.symm ((s i).v z) (a.v x)] at t
  have t' := D.triangle ((s i).v z) (b.v y) ((s j).v w)
  exact ⟨i,li,ui,j,rj,vj,z,hz,w,hw,by nlinarith⟩

theorem balanced_chord (geo : Geodesic D) (C : Nat) (hyp : Rips.FourPoint D C)
    (p : Nat → V) (s : Nat → Arc D) (fst : ∀i, (s i).first=p i) (lst : ∀i, (s i).last=p (i+1))
    (n : Nat) (four : 4 ≤ n) (loop_ : p n = p 0) :
    ∃ i < n, ∃j < n, i ≤ j ∧ n/4 ≤ j-i ∧ n/4 ≤ n-(j-i) ∧
      SidesNear (s i) (s j) ((8*C+1)+4*C*(n.log2+2)) := by
  let t := n/4
  let k := n.log2+1
  have pos : 0 < t := by dsimp [t]; omega
  have total : n < 2^k := Nat.lt_log2_self
  have three : 3*t ≤ n := by dsimp [t]; omega
  have lastp : 0 < n-3*t := by dsimp [t]; omega
  obtain ⟨a,a0,a1,_⟩ := geo (p 0) (p t)
  obtain ⟨b,b0,b1,_⟩ := geo (p t) (p (2*t))
  obtain ⟨c,c0,c1,_⟩ := geo (p (2*t)) (p (3*t))
  obtain ⟨d,d0,d1,_⟩ := geo (p (3*t)) (p n)
  rcases opposite geo C hyp a b c d (a1.trans b0.symm) (b1.trans c0.symm)
    (c1.trans d0.symm) (d1.trans (loop_.trans a0.symm)) with lr|lr
  · obtain ⟨i,_,it,j,sj,jt,hit⟩ := paired_blocks geo C hyp p s fst lst k 0 t (2*t) t pos pos
      (by omega) (by omega) a c a0 (by simpa using a1) c0 (by rwa [show 2*t+t=3*t by omega]) _ lr
    exact ⟨i,by omega,j,by omega,by omega,by change t ≤ _; omega,by change t ≤ _; omega,hit⟩
  · obtain ⟨i,si,it,j,sj,jt,hit⟩ := paired_blocks geo C hyp p s fst lst k t t (3*t) (n-3*t) pos lastp
      (by omega) (by omega) b d b0 (by rwa [show t+t=2*t by omega]) d0
      (by rwa [show 3*t+(n-3*t)=n by omega]) _ lr
    exact ⟨i,by omega,j,by omega,by omega,by change t ≤ _; omega,by change t ≤ _; omega,hit⟩

#print axioms balanced_chord
end WellNestedWordProblem.CubicalGeometry.Polygon

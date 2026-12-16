import WNGeometryCosetProjection

/-! Nearest points on quasiconvex edge cosets are visible on
joining geodesics. If two edge cosets have uniformly bounded
coarse intersections, their mutual projections have bounded diameter. -/
namespace WellNestedWordProblem.Geometry.Transverse

open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
variable {V : Type} {D : Distance V}

theorem nearest_point_near_joining_arc (geo : Geodesic D) (C Q : ℕ)
    (hyp : Rips.FourPoint D C) (A : Set V) (qA : SetConvex D A Q) (p : Arc D)
    (last : p.last∈A) {z : V} (hz : z∈A)
    (nearestZ : ∀ y∈A,D.d p.first z≤D.d p.first y) :
    ∃ i≤p.n,D.d z (p.v i)≤Q+6*C+1 := by
  let R := Q+4*C+1
  by_cases near : D.d z p.last≤R
  · exact ⟨p.n,le_rfl,near.trans (by dsimp [R]; omega)⟩
  obtain ⟨a,start,finish,len⟩ := geo z p.last
  obtain ⟨l,left,right,_⟩ := geo z p.first
  have size : R≤a.n := by rw [len]; omega
  have fromStart : D.d z (a.v R)=R := by rw [←start]; exact a.from_first R size
  have inside := qA a (start ▸ hz) (finish ▸ last) R size
  rcases triangle_near C hyp a l p.rev (start.trans left.symm)
    (finish.trans (Arc.rev_first p).symm) (right.trans (Arc.rev_last p).symm) R size with
    ⟨j,jLen,close⟩ | ⟨i,valid,close⟩
  · obtain ⟨u,hu,reach⟩ := inside
    have opt := nearestZ u hu
    have n := l.endpoints
    rw [left,right,D.symm z p.first] at n
    have f := l.from_first j jLen
    rw [left] at f
    have t := l.to_last j jLen
    rw [right] at t
    have first := D.triangle z (l.v j) (a.v R)
    rw [fromStart,f,D.symm (l.v j) (a.v R)] at first
    have second := D.triangle p.first (l.v j) (a.v R)
    rw [D.symm p.first (l.v j),t,D.symm (l.v j) (a.v R)] at second
    have third := D.triangle p.first (a.v R) u
    dsimp [R] at *
    omega
  · refine ⟨p.n-i,Nat.sub_le ..,?_⟩
    change D.d (a.v R) (p.v (p.n-i))≤2*C at close
    have bound : R+2*C≤Q+6*C+1 := by dsimp [R];omega
    exact (D.triangle z (a.v R) (p.v (p.n-i))).trans
      ((Nat.add_le_add fromStart.le close).trans bound)

theorem distinct_edge_cosets_have_bounded_projections (geo : Geodesic D) (C Q K B : ℕ)
    (hyp : Rips.FourPoint D C) {A S : Set V}
    (qA : SetConvex D A Q) (qS : SetConvex D S K)
    (overlap : ∀ u∈A, ∀ v∈A, (∃ x∈S,D.d u x≤Q+12*C+K+1) →
      (∃ y∈S,D.d v y≤Q+12*C+K+1) → D.d u v≤B)
    {p q x y : V} (hp : p∈A) (hq : q∈A) (hx : x∈S) (hy : y∈S)
    (atP : ∀ u∈A,D.d x p≤D.d x u) (atQ : ∀ u∈A,D.d y q≤D.d y u) :
    D.d p q≤max (2*(Q+8*C+1)) B := by
  by_cases short : D.d p q≤2*(Q+8*C+1)
  · exact short.trans (le_max_left ..)
  have diff : 2*(Q+8*C+1)≤D.d p q := by omega
  have pNear := projected_near geo C hyp A S Q K qA qS p q x y hp hq hx hy atP atQ diff
  have qNear := projected_near geo C hyp A S Q K qA qS q p y x hq hp hy hx atQ atP
    (diff.trans_eq (D.symm p q))
  exact (overlap p hp q hq pNear qNear).trans (le_max_right ..)

theorem fixed_edge_projection_visits_joining_arc (geo : Geodesic D) (C Q K B : ℕ)
    (hyp : Rips.FourPoint D C) {A S : Set V}
    (qA : SetConvex D A Q) (qS : SetConvex D S K)
    (overlap : ∀ u∈A, ∀ v∈A, (∃ x∈S,D.d u x≤Q+12*C+K+1) →
      (∃ y∈S,D.d v y≤Q+12*C+K+1) → D.d u v≤B)
    (a : Arc D) (first : a.first∈S) (last : a.last∈A)
    {z s : V} (hz : z∈A) (hs : s∈S) (nearestZ : ∀ y∈A,D.d s z≤D.d s y) :
    ∃ i≤a.n,D.d z (a.v i)≤max (2*(Q+8*C+1)) B+Q+6*C+1 := by
  obtain ⟨u,hu,nearU⟩ := nearest A ⟨z,hz⟩ a.first
  have bounded := distinct_edge_cosets_have_bounded_projections geo C Q K B hyp qA qS
    overlap hz hu hs first nearestZ nearU
  obtain ⟨i,valid,hit⟩ := nearest_point_near_joining_arc geo C Q hyp A qA a last hu nearU
  exact ⟨i,valid,(D.triangle z u (a.v i)).trans (by omega)⟩

#print axioms fixed_edge_projection_visits_joining_arc
end WellNestedWordProblem.Geometry.Transverse

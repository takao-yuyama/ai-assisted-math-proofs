import WellNestedWordProblem.MalnormalSpecialQuotients.ConvexOrbitStabilizer

/-! A subset of orbit sites uniformly dense in a convex set
pulls back to a quasiconvex subset of the acting group. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
open scoped Classical
noncomputable section

variable {G V : Type} [Group G] [MulAction G V] {d : Distance G} {D : Distance V}

theorem convex_orbit_pullback_quasiconvex
    (C : ℕ) (hyperbolic : Rips.FourPoint d C) (geodesic : Geodesic D)
    (o : V) (R : ℕ)
    (isometric : ∀ (g : G) x y,D.d (g • x) (g • y)=D.d x y)
    (left : ∀ g x y : G,d.d (g*x) (g*y)=d.d x y)
    (proper : ∀ r,{g : G | D.d o (g • o)≤r}.Finite)
    (L : ℕ) (lip : ∀ g h : G,D.d (g • o) (h • o)≤L*d.d g h) :
    ∃ Q : ℕ,∀ (A : Set V),GateBridge.Convex D A → ∀ (S : Set G),
      (∀ g∈S,g • o∈A) → (∀ x∈A,∃ g∈S,D.d x (g • o)≤R) → SetConvex d S Q := by
  obtain ⟨B,short⟩ := orbit_properness_has_uniform_word_bounds o isometric left proper (2*R+1)
  let P := 2*R+L+2
  obtain ⟨Q,track⟩ := Tracking.geodesic_tracks C B P hyperbolic
  refine ⟨Q,?_⟩
  intro A convex S contained near arc first last i iBound
  let g := arc.first
  let h := arc.last
  obtain ⟨s,atStart,atEnd,_⟩ := geodesic (g • o) (h • o)
  have inside (i : ℕ) (bound : i ≤ s.n) : s.v i∈A := by
    apply convex _ (atStart.symm ▸ (contained g first)) _ (atEnd.symm ▸ (contained h last))
    rw [s.from_first i bound,s.to_last i bound,s.endpoints]
    omega
  let w (j : ℕ) := s.v (min j s.n)
  have starts : w 0=g • o := by simpa [w,Arc.first] using atStart
  have ends : w (s.n+1)=h • o := by simpa [w,Arc.last] using atEnd
  have exists_ (j : ℕ) : ∃ x∈S,D.d (w j) (x • o) ≤ R ∧ (j=0 → x=g) ∧ (j=s.n+1 → x=h) := by
    by_cases j0 : j=0
    · subst j
      exact ⟨g,first,by rw [starts,D.refl];omega,fun _=>rfl,fun no=>(by omega : False).elim⟩
    · by_cases je : j=s.n+1
      · subst j
        exact ⟨h,last,by rw [ends,D.refl];omega,fun no=>(by omega : False).elim,fun _=>rfl⟩
      · obtain ⟨x,mem,close⟩ := near (w j) (inside (min j s.n) (min_le_right ..))
        exact ⟨x,mem,close,fun no=>(j0 no).elim,fun no=>(je no).elim⟩
  choose f member close firstRead lastRead using exists_
  have wallDist (i j : ℕ) (ij : i ≤ j) : D.d (w i) (w j)=min j s.n-min i s.n := by
    exact s.iso _ _ (min_le_min_right _ ij) (min_le_right ..)
  have stepSize (j : ℕ) : D.d (f j • o) (f (j+1) • o) ≤ 2*R+1 := by
    have t := D.triangle (f j • o) (w j) (f (j+1) • o)
    have t' := D.triangle (w j) (w (j+1)) (f (j+1) • o)
    have h₀ := close j
    have h₁ := close (j+1)
    rw [D.symm (f j • o) (w j)] at t
    rw [wallDist j (j+1) (by omega)] at t'
    omega
  have param (i j : ℕ) (ij : i ≤ j) (jn : j ≤ s.n+1) : j-i ≤ P*(d.d (f i) (f j)+1) := by
    have x := close i
    have y := close j
    have mid := D.triangle (w i) (f i • o) (w j)
    have tail := D.triangle (f i • o) (f j • o) (w j)
    rw [D.symm (f j • o) (w j)] at tail
    have leGroup := lip (f i) (f j)
    have reduced : j-i ≤ (min j s.n-min i s.n)+1 := by omega
    rw [wallDist i j ij] at mid
    have coarse : j-i ≤ 2*R+L*d.d (f i) (f j)+1 := by omega
    let t := d.d (f i) (f j)
    change j-i ≤ P*(t+1)
    exact coarse.trans (by dsimp [P];nlinarith only [Nat.zero_le (R*t),Nat.zero_le L,Nat.zero_le t])
  let path : Tracking.QuasiPath d B P := ⟨s.n+1,f,fun j _=>short _ _ (stepSize j),param⟩
  obtain ⟨j,_,closeWord⟩ := track path arc (firstRead 0 rfl).symm (lastRead (s.n+1) rfl).symm i iBound
  exact ⟨f j,member j,closeWord⟩


end
end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.convex_orbit_pullback_quasiconvex

import WellNestedWordProblem.MalnormalSpecialQuotients.QuasigeodesicTracking
import WellNestedWordProblem.MalnormalSpecialQuotients.AllBasedWallProjections

/-! A convex carrier with a cocompact stabilizer gives a
quasiconvex subgroup in the ambient word metric. Read a carrier
geodesic by nearby subgroup orbit points and track the word
geodesic by that sequence. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
open scoped Classical Pointwise
noncomputable section

variable {G V : Type} [Group G] [MulAction G V] {d : Distance G} {D : Distance V}

theorem orbit_properness_has_uniform_word_bounds (o : V)
    (isometric : ∀ (g : G) x y,D.d (g • x) (g • y)=D.d x y)
    (left : ∀ g x y : G,d.d (g*x) (g*y)=d.d x y)
    (proper : ∀ r,{g : G | D.d o (g • o) ≤ r}.Finite) (r : ℕ) :
    ∃ B : ℕ,∀ g h : G,D.d (g • o) (h • o) ≤ r → d.d g h ≤ B := by
  let F := (proper r).toFinset
  refine ⟨F.sup (d.d 1),?_⟩
  intro g h near
  have move := isometric g⁻¹ (g • o) (h • o)
  rw [inv_smul_smul,←mul_smul] at move
  have inside : g⁻¹*h∈F := by
    apply (Set.Finite.mem_toFinset (proper r)).mpr
    change D.d o ((g⁻¹*h) • o) ≤ r
    rwa [move]
  have upper := Finset.le_sup (f:=d.d 1) inside
  have read := left g⁻¹ g h
  rw [inv_mul_cancel] at read
  exact read ▸ upper

theorem orbit_lipschitz_of_finite_unit_ball (o : V) (geo : Geodesic d)
    (isometric : ∀ (g : G) x y,D.d (g • x) (g • y)=D.d x y)
    (left : ∀ g x y : G,d.d (g*x) (g*y)=d.d x y)
    (finite : {g : G | d.d 1 g ≤ 1}.Finite) :
    ∃ L : ℕ,∀ g h : G,D.d (g • o) (h • o) ≤ L*d.d g h := by
  let F := finite.toFinset
  let cost (g : G) := D.d o (g • o)
  let L := F.sup cost
  have unit (g h : G) (near : d.d g h ≤ 1) : D.d (g • o) (h • o) ≤ L := by
    have between := left g⁻¹ g h
    rw [inv_mul_cancel] at between
    have member : g⁻¹*h∈F := (Set.Finite.mem_toFinset finite).mpr (between.trans_le near)
    have move := isometric g⁻¹ (g • o) (h • o)
    rw [inv_smul_smul,←mul_smul] at move
    have bound : D.d o ((g⁻¹*h) • o) ≤ L := Finset.le_sup (f:=cost) member
    rwa [move] at bound
  refine ⟨L,?_⟩
  intro g h
  obtain ⟨s,start,finish,len⟩ := geo g h
  have estimate (i : ℕ) (inside : i ≤ s.n) : D.d (g • o) (s.v i • o) ≤ L*i := by
    induction i with
    | zero =>
      change D.d (g • o) (s.first • o) ≤ L*0
      rw [start,D.refl,Nat.mul_zero]
    | succ i ih =>
      have next : d.d (s.v i) (s.v (i+1)) ≤ 1 := by
        rw [s.iso i (i+1) (by omega) inside]
        omega
      calc
        _ ≤ D.d (g • o) (s.v i • o)+D.d (s.v i • o) (s.v (i+1) • o) := D.triangle ..
        _ ≤ L*i+L := Nat.add_le_add (ih (by omega)) (unit _ _ next)
        _ = L*(i+1) := (Nat.mul_succ L i).symm
  have last := estimate s.n le_rfl
  change D.d (g • o) (s.last • o) ≤ L*s.n at last
  rwa [finish,len] at last

theorem quasiconvex_cocompact_carrier_group_quasiconvex
    (C : ℕ) (hyperbolic : Rips.FourPoint d C) (geodesic : Geodesic D)
    (A : Set V) (R₀ : ℕ) (convex : SetConvex D A R₀) (o : V) (atO : o∈A)
    (S : Subgroup G) (stable : ∀ g∈S,g • A=A) (bank : HasOrbitBank S A)
    (isometric : ∀ (g : G) x y,D.d (g • x) (g • y)=D.d x y)
    (left : ∀ g x y : G,d.d (g*x) (g*y)=d.d x y)
    (proper : ∀ r,{g : G | D.d o (g • o) ≤ r}.Finite)
    (L : ℕ) (lip : ∀ g h : G,D.d (g • o) (h • o) ≤ L*d.d g h) :
    ∃ Q : ℕ,∀ arc : Arc d,arc.first∈S → arc.last∈S →
      ∀ i ≤ arc.n,∃ v∈S,d.d (arc.v i) v ≤ Q := by
  obtain ⟨R₁,near⟩ := finite_orbit_bank_has_uniform_distance_to_orbit isometric S A o bank
  let R := R₀+R₁
  obtain ⟨B,short⟩ := orbit_properness_has_uniform_word_bounds o isometric left proper (2*R+1)
  let P := 2*R+L+2
  obtain ⟨Q,track⟩ := Tracking.geodesic_tracks C B P hyperbolic
  refine ⟨Q,?_⟩
  intro arc first last i iBound
  let g := arc.first
  let h := arc.last
  have put (u : S) : u.val • o∈A :=
    stable u.val u.property ▸ Set.smul_mem_smul_set atO
  obtain ⟨s,atStart,atEnd,_⟩ := geodesic (g • o) (h • o)
  have nearArc (i : ℕ) (bound : i ≤ s.n) : ∃ x∈S,D.d (s.v i) (x • o)≤R := by
    obtain ⟨u,hu,close⟩ := convex s (atStart.symm ▸ put ⟨g,first⟩) (atEnd.symm ▸ put ⟨h,last⟩) i bound
    obtain ⟨x,hx,ur⟩ := near u hu
    exact ⟨x,hx,(D.triangle ..).trans (Nat.add_le_add close ur)⟩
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
      · obtain ⟨x,mem,close⟩ := nearArc (min j s.n) (min_le_right ..)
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

theorem convex_cocompact_carrier_group_quasiconvex
    (C : ℕ) (hyperbolic : Rips.FourPoint d C) (geodesic : Geodesic D)
    (A : Set V) (convex : GateBridge.Convex D A) (o : V) (atO : o∈A)
    (S : Subgroup G) (stable : ∀ g∈S,g • A=A) (bank : HasOrbitBank S A)
    (isometric : ∀ (g : G) x y,D.d (g • x) (g • y)=D.d x y)
    (left : ∀ g x y : G,d.d (g*x) (g*y)=d.d x y)
    (proper : ∀ r,{g : G | D.d o (g • o) ≤ r}.Finite)
    (L : ℕ) (lip : ∀ g h : G,D.d (g • o) (h • o) ≤ L*d.d g h) :
    ∃ Q : ℕ,∀ arc : Arc d,arc.first∈S → arc.last∈S →
      ∀ i ≤ arc.n,∃ v∈S,d.d (arc.v i) v ≤ Q := by
  apply quasiconvex_cocompact_carrier_group_quasiconvex C hyperbolic geodesic A 0 ?_ o atO S
    stable bank isometric left proper L lip
  intro a first last i inside
  refine ⟨a.v i,convex a.first first a.last last (a.v i) ?_,by rw [D.refl]⟩
  rw [a.from_first i inside,a.to_last i inside,a.endpoints]
  omega

end
end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.convex_cocompact_carrier_group_quasiconvex

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.quasiconvex_cocompact_carrier_group_quasiconvex

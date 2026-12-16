import SurfaceMCFGCheegerBounds
import SurfaceMCFGConclusion

/-! Rational maximal slopes are incompatible with the two Euler comparisons
on a self-dual surface Cayley graph. No geometric theorem is assumed. -/
namespace WellNestedWordProblem.SurfaceMCFG.Patches
open WellNestedWordProblem.SurfaceMCFG.Cayley
open WellNestedWordProblem.SurfaceMCFG.Cells (FaceUpper)
open WellNestedWordProblem.SurfaceMCFG.Binary (Point)

private theorem outside_algebra (d u v E F p : Int) (edge : 2*E=d*F+p)
    (raw : 2*u*E≤(d*u-v)*(E+1-F)) :
    (4*u-(d-2)*((d-2)*u-v))*F≤((d-2)*u-v)*p+2*(d*u-v) := by
  have identity : ((d-2)*u-v)*p+2*(d*u-v)-(4*u-(d-2)*((d-2)*u-v))*F=
      2*((d*u-v)*(E+1-F)-2*u*E) := by
    rw [show p=2*E-d*F by omega]; grind
  omega

theorem outer_transform {g : Nat} (pos : 2≤g) {u v : Int} (hu : 0≤u)
    (bound : (dual g).Lower u v) : (dual g).Lower (excess g*u-v) (4*u-excess g*(excess g*u-v)) := by
  let d := valence g
  let s := excess g
  let a := s*u-v
  let b := 4*u-s*a
  have up := slope_upper (by omega : 0<g) hu bound
  have nonneg : 0≤a := by change 0≤excess g*u-v; omega
  have delta : 0≤d*u-v := by
    change v≤(d-2)*u at up
    grind
  have primalBound := (lower_transfer g u v).mpr bound
  have finite (F : List (Vertex g)) (nd : F.Nodup) (con : (dual g).Connected F) (o : Vertex g) (ho : o∈F) :
      b*(F.length:Int)≤a*((dual g).border F).length+2*(d*u-v) := by
    let E := (dual g).star F
    let K := (primal g).ends E
    have kn : K.Nodup := Cells.unique_nodup _
    have sub : E⊆(primal g).inside K := fun e he => ((primal g).mem_inside ..).mpr ((primal g).ends_all E e he)
    have sz : (E.length:Int)≤((primal g).inside K).length := Int.ofNat_le.mpr (((dual g).star_nodup F).length_le_of_subset sub)
    have ka := primalBound K kn
    have hs := (integer_sizes (primal g) K kn).2
    rw [primal_degree] at hs
    change 2*((primal g).inside K).length=d*(K.length:Int)-((primal g).border K).length at hs
    have m := congrArg (fun z : Int => u*z) hs
    have a1 := Int.mul_le_mul_of_nonneg_left sz (show 0≤2*u by omega)
    have control : 2*u*(E.length:Int)≤(d*u-v)*(K.length:Int) := by grind
    have eul := Int.ofNat_le.mpr (euler_outer (by omega : 0<g) F nd con o ho)
    have empty : (K.length:Int)≤(E.length:Int)+1-(F.length:Int) := by dsimp [K,E]; omega
    have last := Int.mul_le_mul_of_nonneg_left empty delta
    have eq := (integer_sizes (dual g) F nd).1
    rw [dual_degree] at eq
    exact outside_algebra d u v _ _ _ eq (Int.le_trans control last)
  apply (dual g).connected_lower
  intro k kn con o ho
  apply remove_error (c := 2*(d*u-v))
  intro n
  obtain ⟨f,fn,fo,fc,sz,p⟩ := repeat_connected (by omega) k kn con o ho n
  have ans := finite f fn fc o fo
  have weighted := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr p) nonneg
  rw [sz,Int.natCast_mul] at ans
  rw [Int.natCast_mul] at weighted
  change ((n+1:Nat):Int)*(b*(k.length:Int))≤((n+1:Nat):Int)*(a*((dual g).border k).length)+_
  grind

theorem bounded_area (g : Nat) (large : 2≤g) :
    ∃p : Point,0<p.len ∧ Binary.Upper (spectrumSet g) p := by
  have base : (dual g).Lower 1 0 := fun k _ => by simp
  let s := excess g
  let z := s*s-4
  have sz : 6≤s := by dsimp [s,excess,valence]; omega
  have sq := Int.mul_self_le_mul_self (by decide : 0≤(6:Int)) sz
  have zp : 0<z := by dsimp [z]; omega
  let p : Point := ⟨z.toNat,s⟩
  have h := inner_transform large (by decide : (0:Int)≤1) (by decide : (0:Int)≤0) base
  have check : (dual g).Lower s z := by simpa [s,z] using h
  have length : (p.len:Int)=z := by change (z.toNat:Int)=z; omega
  refine ⟨p,by omega,Cells.word_upper_of_face (by omega) p (by change 0≤s; omega) ((lower_face ..).mp ?_)⟩
  rw [length]; exact check

private theorem square_algebra (s u v : Int) (a : u*(s*(s*u+v)-4*u)≤v*(s*u+v))
    (b : u*(4*u-s*(s*u-v))≤v*(s*u-v)) : v*v=(s*s-4)*u*u := by
  have i : v*(s*u+v)-u*(s*(s*u+v)-4*u)=v*v-(s*s-4)*u*u := by grind
  have j : v*(s*u-v)-u*(4*u-s*(s*u-v))=(s*s-4)*u*u-v*v := by grind
  omega

theorem no_rational (g : Nat) (large : 2≤g) : ¬Binary.RationalSup (spectrumSet g) := by
  rintro ⟨p,hp,upper,best⟩
  let u := p.cost
  let v := (p.len:Int)
  let s := excess g
  have su : 6≤s := by dsimp [s,excess,valence]; omega
  have vp : 0<v := by dsimp [v]; omega
  have bound : (dual g).Lower u v :=
    (lower_face g p).mpr (Cells.face_upper_of_word (by omega) p upper)
  have un : 0<u := by
    have test := bound [origin g] (by simp)
    simp only [List.length_singleton,Int.cast_ofNat_Int,Int.mul_one] at test
    apply Classical.byContradiction
    intro no
    have n := Int.mul_nonpos_of_nonpos_of_nonneg (show u≤0 by omega) (show 0≤(((dual g).border [origin g]).length:Int) by omega)
    omega
  have best_ (x y : Int) (x0 : 0≤x) (low : (dual g).Lower x y) : u*y≤v*x := by
    by_cases yp : 0<y
    · let q : Point := ⟨y.toNat,x⟩
      have den : (q.len:Int)=y := by change (y.toNat:Int)=y; omega
      have h : (dual g).Lower q.cost (q.len:Int) := den ▸ low
      have U := Cells.word_upper_of_face (by omega : 0<g) q x0 ((lower_face ..).mp h)
      have b := best q (by omega) U
      change u*(q.len:Int)≤x*v at b; rw [den,Int.mul_comm x v] at b
      exact b
    · exact Int.le_trans (Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)) (Int.mul_nonneg (by omega) x0)
  have up := slope_upper (by omega : 0<g) (by omega : 0≤u) bound
  have minus : 0≤s*u-v := by change 0≤excess g*u-v; omega
  have plus : 0≤s*u+v := Int.add_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
  have a := best_ (s*u+v) (s*(s*u+v)-4*u) plus (inner_transform large (by omega) (by omega) bound)
  have b := best_ (s*u-v) (4*u-s*(s*u-v)) minus (outer_transform large (by omega) bound)
  have square : v*v=(s*s-4)*u*u := square_algebra s u v a b
  have den : (u.toNat:Int)=u := by omega
  exact nonsquare_times_square s (by omega) u.toNat (by omega) v (by rw [den]; exact square)

theorem no_width {g k : Nat} (large : 2≤g) (room : 2^(2*k)≤g) : ¬Inverse.HasAt k (@Null g) := by
  rintro ⟨N,rs,root,pos,wf,lang⟩
  have h := rational_surface_slope (N := N) (rs := rs) (root := root) (K := k)
    ⟨pos,room,fun p hp => (wf p hp).2,fun p hp => (wf p hp).1,fun w => (lang w).mp⟩
    (fun w => (lang w).mpr) (bounded_area g large)
  exact no_rational g large h

/-- Exclusion at any fixed width, also for grammars obtained by transduction. -/
theorem no_surface_at (g k : Nat) (large : 2≤g) : ¬Inverse.HasAt k (@Null g) := by
  cases g with
  | zero => omega
  | succ m =>
    intro low
    let n := 2^(2*k)
    have npos : 0<n := Nat.pow_pos (by decide)
    have pos : 0<m := by omega
    have nz := Nat.mul_pos npos pos
    have room : n≤n*m+1 := by have h := Nat.mul_le_mul_left n pos; rw [Nat.mul_one] at h; omega
    exact no_width (by omega : 2≤n*m+1) room (tower_width k m (2*k) low)

/-- The standard word problem of a closed orientable surface of genus at
least two is not multiple context-free, with no external geometric premise. -/
theorem no_surface_mcfg (g : Nat) (large : 2≤g) : ¬WellNestedWordProblem.ThreeTree.Standard.HasMCFG (@Null g) := by
  intro std
  obtain ⟨k,low⟩ := at_of_standard (Letter.a ⟨0,by omega⟩ true) std
  exact no_surface_at g k large low

#print axioms no_surface_mcfg
end WellNestedWordProblem.SurfaceMCFG.Patches

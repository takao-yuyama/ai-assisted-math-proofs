import SurfaceMCFGFinite
import SurfaceMCFGSlope

/-! Surface-specific obstruction. The only geometric input to the final theorem
is an explicit cut for the ratios of signed area to word length. -/

namespace WellNestedWordProblem.SurfaceMCFG
open WellNestedWordProblem.WellNestedInsertion (RawLanguage)
open WellNestedWordProblem.SurfaceMCFG.Binary (Point Dom Upper RationalSup)
open WellNestedWordProblem.ThreeTree.Grammar

def spectrumSet (g : Nat) (p : Point) := ∃ w : Word g,Null w ∧ w.length=p.len ∧ area w=p.cost

theorem inverse_area (g : Nat) (pos : 0<g) (letter : Letter g) : area [letter,inverse letter]=0 := by
  let q : Probe := fun _ => 1
  have e := energy_positive (q := q) (i := 0) pos (by decide)
  have c := (null_trace (Presentation.cancel letter) q).2.2
  rw [trace_cancel] at c
  change 0=2*area [letter,inverse letter]*energy q g at c
  have eq : 2*area [letter,inverse letter]*energy q g=0*energy q g := by rw [←c]; simp
  have van := Int.eq_of_mul_eq_mul_right (show energy q g≠0 by omega) eq
  omega

theorem rational_surface_slope {rs : Rules N g} (H : Hypotheses rs root K)
    (complete : ∀w,Null w→RawLanguage rs root w)
    (bounded : ∃r,0<r.len ∧ Upper (spectrumSet g) r) : RationalSup (spectrumSet g) := by
  have spectrum_eq : spectrumSet g=Binary.Generates (table rs root K) none := by
    funext p
    apply propext
    rw [←binary_spectrum H]
    exact ⟨fun ⟨w,h,rest⟩ => ⟨w,complete _ h,rest⟩,fun ⟨w,h,rest⟩ => ⟨w,H.sound _ h,rest⟩⟩
  have genus : 0<g := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0<2)) H.room
  let t : Letter g := .a ⟨0,genus⟩ true
  have z : spectrumSet g ⟨2,0⟩ := ⟨[t,inverse t],.cancel t,rfl,inverse_area g genus _⟩
  rw [spectrum_eq] at bounded z ⊢
  exact Binary.finite_rational_sup _ _ bounded ⟨_,z,by decide,rfl⟩

def radicand (g : Nat) : Int := (4*(g:Int)-2)*(4*(g:Int)-2)-4

/-- No integer ratio is the square root of the radicand. An exact solution
would give another with smaller denominator by (x,y) ↦ (dx−ny,dy−x). -/
theorem nonsquare_times_square (d : Int) (hd : 4≤d) (y : Nat) (hy : 0<y) (x : Int) :
    x*x≠(d*d-4)*(y:Int)*(y:Int) := by
  induction y using Nat.strongRecOn generalizing x with
  | ind y ih =>
    intro eq
    let u := (x.natAbs : Int)
    let v := (y : Int)
    have uv : u*u=(d*d-4)*v*v := (Int.natAbs_mul_self' _).trans eq
    have vp : 0<v := by dsimp [v]; omega
    have up : 0≤u := by dsimp [u]; omega
    have vv := Int.mul_pos vp vp
    have uvHi : u<d*v := by
      apply Classical.byContradiction
      intro out
      have h := Int.mul_self_le_mul_self (Int.mul_nonneg (by omega : 0≤d) (by omega : 0≤v)) (show d*v≤u by omega)
      grind
    have uvLo : (d-1)*v<u := by
      apply Classical.byContradiction
      intro out
      have h := Int.mul_self_le_mul_self up (show u≤(d-1)*v by omega)
      have diff := Int.mul_pos (show 0<2*d-5 by omega) vv
      grind
    let k := (d*v-u).toNat
    have repr : (k:Int)=d*v-u := by dsimp [k]; omega
    have small : k<y := by
      have shrink : (k:Int)<v := by grind
      dsimp [v] at shrink
      omega
    have hsmall : 0<k := by omega
    let j := d*u-(d*d-4)*v
    have next : j*j=(d*d-4)*(k:Int)*(k:Int) := by
      rw [repr]
      have factor := congrArg (fun z : Int => 4*z) uv
      dsimp [j]; grind
    exact ih k small hsmall j next

/-- All rational upper bounds for the signed area slopes of the regular
surface tiling, expressed without real numbers or a square-root operator. -/
def TilingCut (g : Nat) : Prop :=
  ∀r : Point,0<r.len → (Upper (spectrumSet g) r ↔
    0≤r.cost ∧ (r.len:Int)*(r.len:Int)≤radicand g*r.cost*r.cost)

theorem tiling_no_rational (g : Nat) (large : 2≤g) (cut : TilingCut g) : ¬RationalSup (spectrumSet g) := by
  rintro ⟨r,rl,ru,best⟩
  let d := 4*(g:Int)-2
  let n := radicand g
  have big : 4≤d := by dsimp [d]; omega
  have npos : 0<n := by
    have sq := Int.mul_self_le_mul_self (by decide : 0≤(4:Int)) big
    change 0<d*d-4
    omega
  obtain ⟨rc,rbound⟩ := (cut r rl).mp ru
  change (r.len:Int)*(r.len:Int)≤n*r.cost*r.cost at rbound
  let x := r.cost
  let y := (r.len : Int)
  have xp : 0<x := by
    have yy := Int.mul_pos (show 0<y by dsimp [y]; omega) (show 0<y by dsimp [y]; omega)
    change 0≤x at rc
    change y*y≤n*x*x at rbound
    by_cases z : x=0
    · rw [z] at rbound; simp at rbound; omega
    · omega
  have yp : 0<y := by dsimp [y]; omega
  have strict : y*y<n*x*x := by
    have z : y*y≠n*x*x := by
      have repr : (x.toNat : Int)=x := by omega
      have nonsq := nonsquare_times_square d big x.toNat (by omega) y
      rw [repr] at nonsq
      exact nonsq
    change y*y≤n*x*x at rbound
    omega
  let a := n*x*x+y*y
  let b := 2*n*x*y
  have bpos : 0<b := Int.mul_pos (Int.mul_pos (Int.mul_pos (by decide) npos) xp) yp
  have apos : 0<a := Int.add_pos (Int.mul_pos (Int.mul_pos npos xp) xp) (Int.mul_pos yp yp)
  let s : Point := ⟨b.toNat,a⟩
  have sy : (s.len:Int)=b := by change ((b.toNat:Nat):Int)=b; omega
  have sl : 0<s.len := by omega
  have su : Upper (spectrumSet g) s := by
    apply (cut s sl).mpr
    refine ⟨by change 0≤a; omega,?_⟩
    change (s.len:Int)*(s.len:Int)≤n*a*a
    rw [sy]
    have sq := Int.sq_nonneg (n*x*x-y*y)
    have proof := Int.mul_nonneg (show 0≤n by omega) sq
    dsimp [a,b]
    grind
  have optimal := best s sl su
  change x*(s.len:Int)≤a*y at optimal
  rw [sy] at optimal
  have improvement := Int.mul_lt_mul_of_pos_right strict yp
  dsimp [a,b] at optimal
  grind

/-- Conditional precisely on the tiling's rational upper cut for signed area. -/
theorem no_grammar_of_tiling_cut {rs : Rules N g} (H : Hypotheses rs root K)
    (complete : ∀w,Null w→RawLanguage rs root w) (large : 2≤g) (cut : TilingCut g) : False := by
  have upper : Upper (spectrumSet g) ⟨1,1⟩ := by
    apply (cut _ (by decide)).mpr
    have sz : 6≤4*(g:Int)-2 := by omega
    have sq := Int.mul_self_le_mul_self (by decide : (0:Int)≤6) sz
    simp [radicand]; omega
  exact tiling_no_rational g large cut (rational_surface_slope H complete ⟨_,by decide,upper⟩)

end WellNestedWordProblem.SurfaceMCFG

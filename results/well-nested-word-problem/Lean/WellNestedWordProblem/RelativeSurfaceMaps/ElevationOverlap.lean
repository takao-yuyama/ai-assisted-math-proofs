import WellNestedWordProblem.RelativeSurfaceMaps.PeriodicTracks
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
namespace WellNestedWordProblem.RelativeSurfaceMaps.AxisCore
open WellNestedWordProblem.RelativeSurfaceMaps.AxisCore.Track
variable {G I:Type} [Group G] (H:Subgroup G)

/-- The distinct unoriented elevations at a subgroup. Their return
translations generate the full stabilizers in the subgroup. -/
structure Elevations (H:Subgroup G) (I:Type) where
  line:I→Track G
  simple:∀i,Function.Injective (line i).at_
  span:I→ℕ
  positive:∀i,0<span i
  shift:I→H
  advance:∀i k,(line i).at_ (k+span i)=(shift i:G)*(line i).at_ k
  separate:∀i j (h:H) (n m:ℤ),n≠0→m≠0→h*shift i^n*h⁻¹=shift j^m→
    i=j ∧ h∈Subgroup.zpowers (shift j)
namespace Elevations
variable {H} (S:Elevations H I)
abbrev Visit:=(i:I)×Fin (S.span i)×Bool
abbrev location (v:S.Visit):=(S.line v.1).at_ v.2.1.val
abbrev viewed (v:S.Visit):=(S.line v.1).viewed v.2.1.val v.2.2

theorem travel (i:I) (k z:ℤ):(S.line i).at_ (k+z*S.span i)=(S.shift i:G)^z*(S.line i).at_ k:=by
  induction z using Int.induction_on with
  | zero=>simp
  | succ n ih=>
    rw [add_mul,one_mul,←add_assoc,S.advance,ih,show (n:ℤ)+1=1+n by omega,zpow_add,zpow_one,mul_assoc]
  | pred u ih=>
    let n:ℤ:=-(u:ℤ)
    change (S.line i).at_ (k+(n-1)*S.span i)=(S.shift i:G)^(n-1)*(S.line i).at_ k
    change (S.line i).at_ (k+n*S.span i)=(S.shift i:G)^n*(S.line i).at_ k at ih
    have a:=S.advance i (k+(n-1)*S.span i)
    have eq:k+(n-1)*(S.span i:ℤ)+S.span i=k+n*S.span i:=by ring
    rw [eq,ih] at a
    have ret:=congrArg (fun x=>(S.shift i:G)⁻¹*x) a
    rw [inv_mul_cancel_left] at ret
    rw [←ret,←mul_assoc,←zpow_neg_one,←zpow_add,show (-1:ℤ)+n=n-1 by omega]

private theorem velocity (i j:I) (x y:ℤ) (u v:Bool) (h:H)
    (agree:∀k:ℤ,(h:G)*(S.line i).at_ (x+orient u*k)=(S.line j).at_ (y+orient v*k)):
    h*S.shift i^(orient u*S.span j)*h⁻¹=S.shift j^(orient v*S.span i):=by
  apply Subtype.ext
  have far:=agree ((S.span i:ℤ)*S.span j)
  have left:orient u*((S.span i:ℤ)*S.span j)=(orient u*S.span j)*S.span i:=by ring
  have right:orient v*((S.span i:ℤ)*S.span j)=(orient v*S.span i)*S.span j:=by ring
  rw [left,right,S.travel,S.travel] at far
  have origin:(h:G)*(S.line i).at_ x=(S.line j).at_ y:=by simpa using agree 0
  rw [←origin,←mul_assoc,←mul_assoc] at far
  have commute:=mul_right_cancel far
  change (h:G)*(S.shift i:G)^_*(h:G)⁻¹=(S.shift j:G)^_
  rw [commute,mul_inv_cancel_right]

private theorem nonzero (b:Bool) (i:I):orient b*(S.span i:ℤ)≠0:=by
  have z:(S.span i:ℤ)≠0:=by exact_mod_cast (S.positive i).ne'
  cases b <;>simp [orient,(S.positive i).ne']

/-- Over a fixed directed lifted segment of the folded core there is
at most one peripheral occurrence, as soon as its length is a common
positive period of the ambient roots. Positions are modulo the
primitive return in the subgroup and include the two orientations. -/
theorem visit_unique (N:ℕ) (pos:0<N) (period:∀i,Function.Periodic (S.line i).step (N:ℤ))
    (p q:S.Visit) (h:H) (start:(h:G)*S.location p=S.location q)
    (match_:∀k:Fin N,(S.viewed p).step k.val=(S.viewed q).step k.val):
    p=q ∧ h=1:=by
  rcases p with ⟨i,x,u⟩;rcases q with ⟨j,y,v⟩
  obtain agree:∀k:ℤ,(h:G)*(S.line i).at_ (x.val+orient u*k)=(S.line j).at_ (y.val+orient v*k):=
    Track.overlap _ _ x.val y.val u v N pos (period i) (period j) h.val start match_
  obtain ⟨rfl,inside⟩:=S.separate i j h _ _ (S.nonzero u j) (S.nonzero v i) (S.velocity i j _ _ u v h agree)
  obtain ⟨z,hz⟩:=inside
  change S.shift i^z=h at hz
  have hit:(S.line i).at_ (x.val+z*S.span i)=(S.line i).at_ y.val:=by
    rw [S.travel];simpa only [←hz,Subgroup.coe_zpow] using start
  have loc:=S.simple i hit
  have zu:z=0:=by
    have xd:=x.isLt;have yd:=y.isLt
    have lo:(0:ℤ)≤x.val:=by omega
    have ls:(x.val:ℤ)<S.span i:=by exact_mod_cast xd
    have rs:(y.val:ℤ)<S.span i:=by exact_mod_cast yd
    have ln:(0:ℤ)≤y.val:=by omega
    rcases lt_trichotomy z 0 with neg|done|pos'
    · have hh:z*(S.span i:ℤ)≤(-1:ℤ)*S.span i:=mul_le_mul_of_nonneg_right (by omega) (by positivity)
      linarith
    · exact done
    · have hh:1*(S.span i:ℤ)≤z*S.span i:=mul_le_mul_of_nonneg_right (by omega) (by positivity)
      linarith
  subst z
  have unit:h=1:=by simpa using hz.symm
  have xy:x=y:=Fin.ext (by simpa using loc)
  subst y
  have uv:orient u=orient v:=by
    have e: (S.line i).at_ (x.val+orient u)=(S.line i).at_ (x.val+orient v):=by simpa [unit] using agree 1
    exact add_left_cancel (S.simple i e)
  have ident:u=v:=by cases u <;>cases v <;>simp_all [orient]
  exact ⟨ident ▸ rfl,unit⟩
#print axioms visit_unique
end Elevations
end WellNestedWordProblem.RelativeSurfaceMaps.AxisCore

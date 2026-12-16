import WNGraphPairDeletedElevation
import Mathlib.GroupTheory.Index

namespace WellNestedWordProblem.GraphPair.Whitehead.Sheets
open Function WellNestedWordProblem.GraphPair.Whitehead.TreeRay
variable {G:Type} [Group G] (H:Subgroup G)

abbrev Sheet := Quotient (QuotientGroup.rightRel H)
def atSheet (x:G):Sheet H:=Quotient.mk'' x

theorem same {x y:G}:atSheet H x=atSheet H y ↔ y*x⁻¹∈H:=by
  exact ⟨fun e=>(QuotientGroup.rightRel_apply).mp (Quotient.exact e),fun h=>Quotient.sound (QuotientGroup.rightRel_apply.mpr h)⟩

def advance (a:G) (q:Sheet H):Sheet H:=Quotient.liftOn q (fun g=>atSheet H (g*a)) (by
  intro x y h
  apply (same H).mpr
  have h' : y*x⁻¹∈H:=QuotientGroup.rightRel_apply.mp h
  simpa [mul_assoc] using h')

@[simp] theorem advance_at (a x:G):advance H a (atSheet H x)=atSheet H (x*a):=rfl
@[simp] theorem advance_one (q:Sheet H):advance H 1 q=q:=by
  induction q using Quotient.inductionOn with | _ x=>change atSheet H (x*1)=_;rw [mul_one];rfl

theorem advance_mul (a b:G) (q:Sheet H):advance H (a*b) q=advance H b (advance H a q):=by
  induction q using Quotient.inductionOn with | _ x=>exact congrArg (atSheet H) (mul_assoc x a b).symm

def travel (a:G):Equiv.Perm (Sheet H) where
  toFun:=advance H a
  invFun:=advance H a⁻¹
  left_inv q:=by rw [← advance_mul];simp
  right_inv q:=by rw [← advance_mul];simp

theorem laps (a:G) (q:Sheet H) (n:ℕ):(travel H a)^[n] q=advance H (a^n) q:=by
  induction n with
  | zero=>simp
  | succ n ih=>rw [iterate_succ_apply',ih,pow_succ,advance_mul];rfl

noncomputable def rep (q:Sheet H):G:= by
  classical
  exact if q=atSheet H 1 then 1 else q.out

theorem represents (q:Sheet H):atSheet H (rep H q)=q:=by
  classical
  by_cases h:q=atSheet H 1
  · simp [rep,h]
  · rw [rep,if_neg h];exact q.out_eq

theorem rep_one :rep H (atSheet H 1)=1:=by
  classical
  simp [rep]

instance finiteSheets [H.FiniteIndex]:Finite (Sheet H):=
  Finite.of_equiv _ (QuotientGroup.quotientRightRelEquivQuotientLeftRel H).symm

noncomputable def projection (x:G):H:=⟨x*(rep H (atSheet H x))⁻¹,(same H).mp (represents H _)⟩

theorem translate (h:H) (x:G):atSheet H (h.val*x)=atSheet H x:=by
  symm; apply (same H).mpr
  simpa [mul_assoc] using h.property

theorem projection_left (h:H) (x:G):projection H (h.val*x)=h*projection H x:=by
  apply Subtype.ext
  change h.val*x*(rep H (atSheet H (h.val*x)))⁻¹=h.val*(x*(rep H (atSheet H x))⁻¹)
  rw [translate,mul_assoc]

theorem projection_mem (x:H):projection H x.val=x:=by
  apply Subtype.ext
  have h:atSheet H x.val=atSheet H 1:=by symm;apply (same H).mpr;simpa using x.property
  simp [projection,h,rep_one]

noncomputable def jump (q:Sheet H) (a:G):H:=⟨rep H q*a*(rep H (advance H a q))⁻¹,by
  apply (same H).mp
  rw [represents,←advance_at,represents]⟩

theorem projection_step (x a:G):projection H (x*a)=projection H x*jump H (atSheet H x) a:=by
  apply Subtype.ext
  change x*a*(rep H (atSheet H (x*a)))⁻¹=
    (x*(rep H (atSheet H x))⁻¹)*(rep H (atSheet H x)*a*(rep H (advance H a (atSheet H x)))⁻¹)
  rw [advance_at];group

#print axioms projection_step
end WellNestedWordProblem.GraphPair.Whitehead.Sheets

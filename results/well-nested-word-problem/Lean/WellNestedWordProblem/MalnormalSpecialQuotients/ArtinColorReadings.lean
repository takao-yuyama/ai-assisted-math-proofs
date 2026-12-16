import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinGeodesicWords
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinPermuted
import Mathlib.GroupTheory.FreeGroup.Reduce

/-! Reading just one colour records the coset of its link at
each crossing. This reading factors through the presented Artin
group into the free group on link cosets with its natural affine
action. The labels can be arbitrary, with no chosen enumeration. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical
noncomputable section
variable {L:Type} (E:L→L→Prop) (a:L)
def linkGroup:=Artin.inducedSubgroup E (link E a)
abbrev Index:=Artin E⧸linkGroup E a
abbrev Target:=WellNestedWordProblem.MalnormalSpecialQuotients.Artin.Permuted (Artin E) (Index E a)
abbrev side (g:Artin E):Target E a:=SemidirectProduct.inr g
abbrev axis (s:Index E a):Target E a:=SemidirectProduct.inl (FreeGroup.of s)

def symbol (b:L):Target E a:=by classical exact if a=b then axis E a (QuotientGroup.mk 1) else side E a (gen E b)

theorem commute_axis (b:L) (lb:link E a b):Commute (side E a (gen E b)) (axis E a (QuotientGroup.mk 1)):=by
  apply WellNestedWordProblem.MalnormalSpecialQuotients.Artin.fixes_commute
  change (QuotientGroup.mk (gen E b*1):Index E a)=QuotientGroup.mk 1
  apply Eq.symm;apply QuotientGroup.eq.mpr
  simp only [inv_one,one_mul,mul_one]
  exact Subgroup.subset_closure ⟨b,lb,rfl⟩

def encoding:Artin E→*Target E a:=by
  classical
  apply artinLift (symbol E a)
  intro b c edge
  by_cases ab:a=b <;>by_cases ac:a=c
  · rw [show b=c from ab.symm.trans ac];exact Commute.refl _
  · subst b;simp only [symbol,ite_true,ite_eq_right ac];exact (commute_axis E a c (.inl edge)).symm
  · subst c;simp only [symbol,ite_true,ite_eq_right ab];exact commute_axis E a b (.inr edge)
  · simp only [symbol,ite_eq_right ab,ite_eq_right ac]
    exact (gen_commute edge).map SemidirectProduct.inr
@[simp] theorem encoding_gen (b:L):encoding E a (gen E b)=symbol E a b:=artinLift_gen ..

def trace (g:Artin E) (w:Word L):List (Index E a×Bool):=by
  classical
  exact match w with
  | []=>[]
  | (b,s)::tail=>if a=b then (QuotientGroup.mk g,s)::trace g tail else trace (g*letter E (b,s)) tail

def freeLetter {T:Type} (x:T) (s:Bool):FreeGroup T:=if s then FreeGroup.of x else (FreeGroup.of x)⁻¹
theorem mk_cons {T:Type} (x:T) (s:Bool) (w:List (T×Bool)):
    FreeGroup.mk ((x,s)::w)=freeLetter x s*FreeGroup.mk w:=by cases s <;>rfl

theorem advance (g:Artin E) (s:Bool):
    side E a g*encoding E a (letter E (a,s))=SemidirectProduct.inl (freeLetter (QuotientGroup.mk g) s)*side E a g:=by
  cases s <;>apply SemidirectProduct.ext <;> simp [side,letter,SquarePaths.signed,symbol,freeLetter,axis]

theorem read_trace (g:Artin E) (w:Word L):FreeGroup.mk (trace E a g w)=(side E a g*encoding E a (eval E w)).left:=by
  classical
  induction w generalizing g with
  | nil=>simp [trace,side];rfl
  | cons d w ih=>
    obtain ⟨b,s⟩:=d
    by_cases eq:a=b
    · subst b
      rw [trace,ite_eq_left rfl,mk_cons,ih,cons_eval,map_mul,←mul_assoc,advance,mul_assoc,SemidirectProduct.mul_left]
      simp
    · rw [trace,ite_eq_right eq,ih,cons_eval,map_mul,←mul_assoc]
      have old:encoding E a (letter E (b,s))=side E a (letter E (b,s)):=by
        cases s <;>simp [letter,SquarePaths.signed,symbol,eq,side]
      rw [old,show side E a g*side E a (letter E (b,s))=side E a (g*letter E (b,s)) from (map_mul ..).symm]

theorem single_valued (g:Artin E) {v w:Word L} (eq:eval E v=eval E w):
    FreeGroup.mk (trace E a g v)=FreeGroup.mk (trace E a g w):=by rw [read_trace,read_trace,eq]

#print axioms single_valued
end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords

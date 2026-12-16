import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinPermuted
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Group

/-! An explicit finite cover of a free product of finite groups and
a finite-rank free group. The product of the finite factors records
the sheet. A finite-factor letter is represented by the two edges
through the centre of its factor coset on that sheet. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Terminal
open Monoid
variable {I J:Type} (D:I→Type) [∀i,Group (D i)]
abbrev Product (D:I→Type) := ∀i,D i
abbrev Factor (D:I→Type) (J:Type) : I⊕J→Type:=Sum.elim D (fun _=>Multiplicative ℤ)
instance factorGroup (i:I⊕J) : Group (Factor D J i):=by cases i <;> dsimp [Factor] <;> infer_instance
abbrev Whole (D:I→Type) [∀i,Group (D i)] (J:Type):=CoprodI (Factor D J)

inductive EdgeLabel (P I J:Type)
  | site:P→I→EdgeLabel P I J
  | free:J→EdgeLabel P I J

instance instMulActionEdgeLabel {P:Type} [Group P] : MulAction P (EdgeLabel P I J) where
  smul p e:=match e with | .site q i=>.site (p*q) i | .free j=>.free j
  one_smul e:=by
    cases e with
    | site q i=>exact congrArg (fun s=>EdgeLabel.site (J:=J) s i) (one_mul q)
    | free _=>rfl
  mul_smul p q e:=by
    cases e with
    | site r i=>exact congrArg (fun s=>EdgeLabel.site (J:=J) s i) (mul_assoc p q r)
    | free _=>rfl

abbrev Label (D:I→Type) (J:Type):=EdgeLabel (Product D) I J
abbrev Cover (D:I→Type) [∀i,Group (D i)] (J:Type):=Artin.Permuted (Product D) (Label D J)

noncomputable def entry (i:I) : D i→*Product D:=by classical exact MonoidHom.mulSingle D i

def includeFinite (i:I): D i→*Whole D J:=CoprodI.of (M:=Factor D J) (i:=.inl i)
def includeFree (j:J): Multiplicative ℤ→*Whole D J:=CoprodI.of (M:=Factor D J) (i:=.inr j)

noncomputable def finiteFactor (i:I) : D i→*Cover D J where
  toFun x:=⟨FreeGroup.of (.site (1:Product D) i)* (FreeGroup.of (.site (entry D i x) i))⁻¹,entry D i x⟩
  map_one':=by apply SemidirectProduct.ext <;> simp
  map_mul' x y:=by
    apply SemidirectProduct.ext
    · change _ = (FreeGroup.of (.site (1:Product D) i:Label D J) * _) * Artin.action _ _ (entry D i x) (_ * _)
      simp only [map_mul,map_inv,Artin.action_of]
      change FreeGroup.of (.site (1:Product D) i:Label D J) * (FreeGroup.of (.site (entry D i x * entry D i y) i))⁻¹ =
        (FreeGroup.of (.site (1:Product D) i:Label D J) * (FreeGroup.of (.site (entry D i x) i))⁻¹) *
        (FreeGroup.of (.site (entry D i x*1) i) * (FreeGroup.of (.site (entry D i x*entry D i y) i))⁻¹)
      rw [mul_one]; group
    · exact map_mul _ _ _

noncomputable def freeFactor (j:J) : Multiplicative ℤ→*Cover D J :=
  SemidirectProduct.inl.comp (zpowersHom _ (FreeGroup.of (.free j:Label D J)))

noncomputable def piece (i:I⊕J) : Factor D J i→*Cover D J:=by
  cases i with
  | inl i=>exact finiteFactor D i
  | inr j=>exact freeFactor D j

noncomputable def encode : Whole D J→*Cover D J:=CoprodI.lift (piece D)

noncomputable def decode : FreeGroup (Label D J)→*Whole D J := FreeGroup.lift (fun e=>match e with
  | .site p i=>CoprodI.of (M:=Factor D J) (i:=.inl i) ((p i)⁻¹)
  | .free j=>CoprodI.of (M:=Factor D J) (i:=.inr j) (Multiplicative.ofAdd (1:ℤ)))

theorem track (g:Whole D J) (p:Product D) : decode D (Artin.action (Product D) (Label D J) p (encode D g).left)=g := by
  classical
  induction g using CoprodI.induction_on generalizing p with
  | one => simp
  | mul a b ia ib =>
    rw [map_mul,SemidirectProduct.mul_left,map_mul,map_mul,ia]
    change a * decode D (Artin.action _ _ p (Artin.action _ _ (encode D a).right (encode D b).left))=a*b
    rw [←MulAut.mul_apply,←map_mul,ib]
  | of i z =>
    rw [encode,CoprodI.lift_of]
    cases i with
    | inl i =>
      change D i at z
      change decode D (Artin.action _ _ p (finiteFactor D (J:=J) i z).left)=_
      change decode D (Artin.action _ _ p (FreeGroup.of (.site (1:Product D) i:Label D J) * (FreeGroup.of (.site (entry D i z) i))⁻¹))=_
      rw [map_mul,map_inv,Artin.action_of,Artin.action_of,map_mul,map_inv]
      change decode D (FreeGroup.of (.site (p*1) i)) * (decode D (FreeGroup.of (.site (p*entry D i z) i)))⁻¹=_
      simp only [decode,FreeGroup.lift_apply_of,mul_one]
      change includeFinite D (J:=J) i ((p i)⁻¹) * (includeFinite D i (((p*entry D i z) i)⁻¹))⁻¹=includeFinite D i z
      have at_i:(entry D i z) i=z:=by simp [entry]
      simp [Pi.mul_apply,at_i,map_inv,map_mul]
    | inr j =>
      change Multiplicative ℤ at z
      change decode D (Artin.action _ _ p (freeFactor D j z).left)=_
      change decode D (Artin.action _ _ p (FreeGroup.of (.free j:Label D J)^z.toAdd))=_
      rw [map_zpow,Artin.action_of,map_zpow]
      change (includeFree D j (Multiplicative.ofAdd (1:ℤ)))^z.toAdd=includeFree D j z
      rw [←map_zpow]; congr 1
      change Multiplicative.ofAdd (z.toAdd • (1:ℤ))=z
      simp

noncomputable def sheet : Whole D J→*Product D:=SemidirectProduct.rightHom.comp (encode D)

noncomputable def word : (sheet D (J:=J)).ker→*FreeGroup (Label D J) where
  toFun g:=(encode D g.val).left
  map_one':=by change (encode D 1).left=1; simp
  map_mul' g h:=by
    have fixed:(encode D g.val).right=1:=g.property
    change (encode D (g.val*h.val)).left=_
    rw [map_mul,SemidirectProduct.mul_left,fixed,map_one]; rfl

theorem word_injective : Function.Injective (word D (J:=J)) := by
  intro x y eq
  apply Subtype.ext
  have eval (z:(sheet D (J:=J)).ker) : decode D (word D z)=z.val:=by simpa [word] using track D z.val 1
  rw [←eval x,←eval y,eq]

theorem free_cover [Finite I] [∀i,Finite (D i)] :
    (sheet D (J:=J)).ker.FiniteIndex ∧ IsFreeGroup (sheet D (J:=J)).ker :=
  ⟨inferInstance,IsFreeGroup.ofMulEquiv (MonoidHom.ofInjective (word_injective (J:=J) D)).symm⟩

#print axioms free_cover
end WellNestedWordProblem.MalnormalSpecialQuotients.Terminal


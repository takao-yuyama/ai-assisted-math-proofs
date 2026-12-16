import WNGraphPairPeripheralAmalgam
import Mathlib.GroupTheory.HNNExtension

namespace WellNestedWordProblem.GraphPair.PeripheralHNN
open Monoid HNNExtension
variable {A:Type} [Group A] (C:Subgroup A)

abbrev Base := Coprod A C
abbrev left : C→*Base C := Coprod.inl.comp C.subtype
abbrev right : C→*Base C := Coprod.inr

noncomputable def first : C≃*(left C).range := MonoidHom.ofInjective (Coprod.inl_injective.comp C.subtype_injective)
noncomputable def second : C≃*(right C).range := MonoidHom.ofInjective Coprod.inr_injective
noncomputable def identify : (left C).range≃*(right C).range := (first C).symm.trans (second C)

theorem identify_first (c:C) : ((identify C (first C c): (right C).range):Base C)=Coprod.inr c := by
  change ((second C ((first C).symm (first C c)):(right C).range):Base C)=_
  rw [MulEquiv.symm_apply_apply]; rfl

abbrev Ext := HNNExtension (Base C) (left C).range (right C).range (identify C)
abbrev Whole (A:Type) [Group A] := Coprod A (Multiplicative Int)
abbrev stable (A:Type) [Group A] : Whole A := Coprod.inr (Multiplicative.ofAdd 1)

def readBase : Base C→*Whole A := Coprod.lift Coprod.inl ((MulAut.conj (stable A)).toMonoidHom.comp (Coprod.inl.comp C.subtype))

private theorem relation (z:(left C).range) : stable A*readBase C z.val=readBase C (identify C z).val*stable A := by
  obtain ⟨c,rfl⟩:=(first C).surjective z
  rw [identify_first]
  change stable A*readBase C (Coprod.inl c.val)=readBase C (Coprod.inr c)*stable A
  simp [readBase,MulAut.conj_apply,mul_assoc]

noncomputable def toWhole : Ext C→*Whole A := HNNExtension.lift (readBase C) (stable A) (relation C)
noncomputable def fromWhole : Whole A→*Ext C := Coprod.lift ((HNNExtension.of:Base C→*Ext C).comp Coprod.inl) (zpowersHom _ HNNExtension.t)

private theorem stable_back : fromWhole C (stable A)=HNNExtension.t := by simp [fromWhole,stable,zpowersHom]
private theorem left_back (a:A) : fromWhole C (Coprod.inl a)=HNNExtension.of (Coprod.inl a:Base C) := by simp [fromWhole]

/-- A free product with an infinite cyclic free factor acts on the HNN
tree having base A*C and identifying the two displayed copies of C.
This realizes the cyclic splitting needed for a subword t a t⁻¹ b. -/
noncomputable def regroup : Whole A≃*Ext C where
  toFun := fromWhole C
  invFun := toWhole C
  left_inv := by
    suffices h:(toWhole C).comp (fromWhole C)=MonoidHom.id _ from DFunLike.congr_fun h
    apply Coprod.hom_ext
    · apply MonoidHom.ext; intro a
      change toWhole C (fromWhole C (Coprod.inl a))=_
      rw [left_back]; simp [toWhole,readBase]
    · apply MonoidHom.ext_mint
      change toWhole C (fromWhole C (stable A))=stable A
      rw [stable_back]; simp [toWhole]
  right_inv := by
    suffices h:(fromWhole C).comp (toWhole C)=MonoidHom.id _ from DFunLike.congr_fun h
    apply HNNExtension.hom_ext
    · apply Coprod.hom_ext
      · apply MonoidHom.ext; intro a
        change fromWhole C (toWhole C (HNNExtension.of (Coprod.inl a)))=_
        simp [toWhole,readBase,left_back]
      · apply MonoidHom.ext; intro c
        change fromWhole C (toWhole C (HNNExtension.of (Coprod.inr c)))=_
        simp only [toWhole,HNNExtension.lift_of,readBase,Coprod.lift_apply_inr,MonoidHom.comp_apply,
          MulEquiv.coe_toMonoidHom,MulAut.conj_apply,map_mul,map_inv,stable_back,left_back]
        have eq := HNNExtension.equiv_eq_conj (φ:=identify C) (first C c)
        rw [identify_first] at eq
        exact eq.symm
    · change fromWhole C (toWhole C HNNExtension.t)=HNNExtension.t
      simp [toWhole,stable_back]
  map_mul' := map_mul _

theorem carried (a:C) (b:A) : regroup C (stable A*Coprod.inl a.val*(stable A)⁻¹*Coprod.inl b)∈
    (HNNExtension.of:Base C→*Ext C).range := by
  refine ⟨Coprod.inr a*Coprod.inl b,?_⟩
  change (HNNExtension.of:Base C→*Ext C) (Coprod.inr a*Coprod.inl b)=fromWhole C (stable A*Coprod.inl a.val*(stable A)⁻¹*Coprod.inl b)
  simp only [map_mul,map_inv,stable_back,left_back]
  have eq:=HNNExtension.equiv_eq_conj (φ:=identify C) (first C a)
  rw [identify_first] at eq
  exact congrArg (fun z=>z*_) eq

end WellNestedWordProblem.GraphPair.PeripheralHNN
#print axioms WellNestedWordProblem.GraphPair.PeripheralHNN.regroup
#print axioms WellNestedWordProblem.GraphPair.PeripheralHNN.carried

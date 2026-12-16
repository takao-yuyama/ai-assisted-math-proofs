import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.RegularWreathProduct
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-! Conjugates of the standard lift of a homomorphism to a regular
wreath product. Values away from a transversal are independently
recoverable from the lift. -/
namespace WellNestedWordProblem.ResidualFreeFactors
open RegularWreathProduct
variable {Q D F:Type} [Group Q] [Group D] [Group F]

noncomputable def representative (H:Subgroup Q) (x:Q) : Q := (Quotient.mk (QuotientGroup.rightRel H) x).out
def Support (H:Subgroup Q) := {x:Q // representative H x ≠ x}

instance instFiniteSupport [Finite Q] (H:Subgroup Q) : Finite (Support H) := by unfold Support; infer_instance

theorem rep_member (H:Subgroup Q) (x:Q) : x*(representative H x)⁻¹∈H := by
  apply (QuotientGroup.rightRel_apply (s:=H)).mp
  exact Quotient.exact (Quotient.out_eq (Quotient.mk (QuotientGroup.rightRel H) x))

theorem rep_translate {H:Subgroup Q} {g:Q} (hg:g∈H) (x:Q) : representative H (g*x)=representative H x := by
  unfold representative
  apply congrArg Quotient.out
  symm; apply Quotient.sound
  apply (QuotientGroup.rightRel_apply (s:=H)).mpr
  simpa using hg

theorem rep_rep (H:Subgroup Q) (x:Q) : representative H (representative H x)=representative H x := by
  unfold representative
  exact congrArg Quotient.out (Quotient.out_eq _)

theorem support_large [Finite Q] (H:Subgroup Q) {g:Q} (hg:g∈H) (ne:g≠1) : Nat.card Q≤2*Nat.card (Support H) := by
  classical
  let _ : Fintype Q := Fintype.ofFinite _
  let fixed (x:Q) := representative H x=x
  let move (x:{q // fixed q}) : Support H := ⟨g*x.val,by
    rw [rep_translate hg,x.property]
    intro eq
    exact ne (mul_right_cancel (show g*x.val=1*x.val by simpa using eq.symm))⟩
  have inj:Function.Injective move := fun x y h => Subtype.ext (mul_left_cancel (congrArg (fun v:Support H=>v.val) h))
  have lower := Nat.card_le_card_of_injective move inj
  have eq := Fintype.card_subtype_compl fixed
  change Fintype.card {x // ¬fixed x}=Fintype.card Q-Fintype.card {x // fixed x} at eq
  have cap := Fintype.card_subtype_le fixed
  change Nat.card {x // fixed x}≤Nat.card {x // ¬fixed x} at lower
  change Nat.card Q≤2*Nat.card {x // ¬fixed x}
  simp only [Nat.card_eq_fintype_card] at lower ⊢
  omega

noncomputable def extension (H:Subgroup Q) (v:Support H→D) (x:Q) : D := by
  classical
  exact if h:representative H x≠x then v ⟨x,h⟩ else 1

noncomputable def twist (f:F→*Q) (v:Support f.range→D) : F→*D ≀ᵣ Q :=
  (MulAut.conj (⟨extension f.range v,1⟩:D ≀ᵣ Q)).toMonoidHom.comp (RegularWreathProduct.inl.comp f)

theorem twist_right (f:F→*Q) (v:Support f.range→D) (g:F) : (twist f v g).right=f g := by
  simp [twist,MulAut.conj_apply]

theorem twist_left (f:F→*Q) (v:Support f.range→D) (g:F) (x:Q) :
    (twist f v g).left x=extension f.range v x*(extension f.range v ((f g)⁻¹*x))⁻¹ := by
  simp [twist,MulAut.conj_apply]

theorem twist_injective (f:F→*Q) : Function.Injective (twist (D:=D) f) := by
  classical
  intro v w eq
  funext x
  obtain ⟨g,id⟩ := rep_member f.range x.val
  have move : (f g)⁻¹*x.val=representative f.range x.val := by rw [id]; group
  have test := congrArg (fun p:F→*D ≀ᵣ Q=>(p g).left x.val) eq
  obtain ⟨x, hx⟩ := x
  simpa [twist_left,move,extension,rep_rep,hx] using test

#print axioms twist_injective
#print axioms support_large
end WellNestedWordProblem.ResidualFreeFactors

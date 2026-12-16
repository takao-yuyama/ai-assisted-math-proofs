import WNResidualFreeLamps
import Mathlib.GroupTheory.ResiduallyFinite
import Mathlib.Data.ZMod.Basic

/-! A residual finite quotient detects all the factors in a proposed finite
free product. Independent lifts to a wreath product bound their number by
twice the size of any generating set. -/
namespace WellNestedWordProblem.ResidualFreeFactors
open RegularWreathProduct
variable {I Q:Type} [Fintype I] [Group Q] [Finite Q] {F:I→Type} [∀i,Group (F i)]

private abbrev Lamp := Multiplicative (ZMod 2)
private abbrev Sites (f:∀i,F i→*Q) := Σ i,Support (f i).range

private noncomputable def familyLift (f:∀i,F i→*Q) (v:Sites f→Lamp) :
    Monoid.CoprodI F →* Lamp ≀ᵣ Q :=
  Monoid.CoprodI.lift (fun i=>twist (f i) (fun x=>v ⟨i,x⟩))

omit [Fintype I] [Finite Q] in
private theorem common_right (f:∀i,F i→*Q) (v:Sites f→Lamp) :
    rightHom.comp (familyLift f v) = Monoid.CoprodI.lift f := by
  apply Monoid.CoprodI.ext_hom
  intro i
  apply MonoidHom.ext
  intro x
  change (familyLift f v (Monoid.CoprodI.of x)).right = Monoid.CoprodI.lift f (Monoid.CoprodI.of x)
  simp [familyLift,twist_right]

theorem number_of_factors (f:∀i,F i→*Q) (nonzero:∀i,∃x:F i,f i x ≠ 1)
    (s:Finset (Monoid.CoprodI F)) (gen:Subgroup.closure (↑s : Set (Monoid.CoprodI F)) = ⊤) :
    Fintype.card I ≤ 2*s.card := by
  classical
  let encode (v:Sites f→Lamp) (p:s×Q) := (familyLift f v p.1.val).left p.2
  have inj : Function.Injective encode := by
    intro v w eq
    have same : familyLift f v = familyLift f w := by
      apply MonoidHom.eq_of_eqOn_dense gen
      intro y hy
      apply RegularWreathProduct.ext
      · funext x
        exact congrFun eq (⟨y,hy⟩,x)
      · exact DFunLike.congr_fun ((common_right f v).trans (common_right f w).symm) y
    funext p
    obtain ⟨i,x⟩ := p
    have hi := congrArg (fun t:Monoid.CoprodI F →* Lamp ≀ᵣ Q => t.comp (Monoid.CoprodI.of (i:=i))) same
    simp only [familyLift,Monoid.CoprodI.lift_comp_of] at hi
    exact congrFun (twist_injective (f i) hi) x
  have count := Nat.card_le_card_of_injective encode inj
  have two : Nat.card Lamp = 2 := by change Nat.card (ZMod 2) = 2; simp
  rw [Nat.card_fun,Nat.card_fun,two] at count
  have le := (Nat.pow_le_pow_iff_right (by decide : (1:Nat) < 2)).mp count
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α:=↥s),Fintype.card_coe] at le
  have big (i:I) : Nat.card Q ≤ 2*Nat.card (Support (f i).range) := by
    obtain ⟨x,hx⟩ := nonzero i
    exact support_large _ ⟨x,rfl⟩ hx
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>big i)
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,← Finset.mul_sum] at total
  rw [show Nat.card (Sites f) = ∑i,Nat.card (Support (f i).range) from Nat.card_sigma] at le
  have bound : Fintype.card I * Nat.card Q ≤ (2*s.card)*Nat.card Q := by
    calc _ ≤ _ := total
         _ ≤ 2*(s.card*Nat.card Q) := Nat.mul_le_mul_left 2 le
         _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right bound (Nat.card_pos (α:=Q))

end WellNestedWordProblem.ResidualFreeFactors
#print axioms WellNestedWordProblem.ResidualFreeFactors.number_of_factors

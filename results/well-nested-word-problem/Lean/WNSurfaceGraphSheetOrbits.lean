import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Tactic
namespace WellNestedWordProblem.SurfaceGraph.Schreier
variable {Q:Type} [Group Q]

noncomputable def cosetSheets (H:Subgroup Q) : (Q ⧸ H)×H ≃ Q where
  toFun s := s.1.out*s.2.val
  invFun q := (QuotientGroup.mk q,⟨(QuotientGroup.mk q : Q ⧸ H).out⁻¹*q,by
    apply QuotientGroup.leftRel_apply.mp
    exact Quotient.exact' (Quotient.out_eq' _)⟩)
  left_inv := by
    rintro ⟨c,h⟩
    have eq : (QuotientGroup.mk (c.out*h.val) : Q ⧸ H)=c :=
      (QuotientGroup.mk_mul_of_mem c.out h.property).trans (Quotient.out_eq' c)
    apply Prod.ext eq
    apply Subtype.ext
    change (QuotientGroup.mk (c.out*h.val) : Q ⧸ H).out⁻¹*(c.out*h.val)=h.val
    rw [eq]; simp
  right_inv := fun q=>by simp

abbrev Components (a:Q) := Q ⧸ Subgroup.zpowers a
noncomputable def baseSheet {a:Q} (c:Components a) : Q := c.out⁻¹
noncomputable def positions [Finite Q] (a:Q) : Components a × Fin (orderOf a) ≃ Q :=
  ((Equiv.prodCongr (Equiv.refl _) (finEquivZPowers (isOfFinOrder_of_finite a))).trans
    (cosetSheets (Subgroup.zpowers a))).trans (Equiv.inv Q)

theorem sheet_at [Finite Q] (a:Q) (c:Components a) (n:Fin (orderOf a)) :
    positions a (c,n)=(a^n.val)⁻¹*baseSheet c := by
  change (c.out*a^n.val)⁻¹=_
  simp [baseSheet]

#print axioms positions
end WellNestedWordProblem.SurfaceGraph.Schreier

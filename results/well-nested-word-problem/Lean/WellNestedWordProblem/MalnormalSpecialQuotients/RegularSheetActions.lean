import WellNestedWordProblem.MalnormalSpecialQuotients.TreeEdgeOrbits
import Mathlib.GroupTheory.GroupAction.Quotient

/-! Two finite permutation actions of equal degree are conjugate if
they have the same kernel and the resulting quotient acts freely. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

noncomputable section

variable {H U : Type} [Group H] [MulAction H U]

private def freeOrbitCoordinates (free : ∀ (h : H) (x : U), h • x = x → h = 1) : Orbit H U × H ≃ U := by
  let q (x : U) : Orbit H U := ⟦x⟧
  have move (h : H) (x : U) : q (h • x) = q x := Quotient.sound ⟨h,rfl⟩
  apply Equiv.ofBijective (fun p => p.2 • p.1.out)
  constructor
  · rintro ⟨i,g⟩ ⟨j,h⟩ eq
    change g • i.out = h • j.out at eq
    have same : i = j :=
      (Quotient.out_eq i).symm.trans ((move g i.out).symm.trans
        ((congrArg q eq).trans ((move h j.out).trans (Quotient.out_eq j))))
    subst j
    have fix : (h⁻¹*g) • i.out = i.out := by rw [mul_smul,eq,inv_smul_smul]
    have gg : g = h := by
      calc
        g = h*(h⁻¹*g) := (mul_inv_cancel_left _ _).symm
        _ = h := by rw [free _ _ fix,mul_one]
    exact Prod.ext rfl gg
  · intro x
    obtain ⟨h,eq⟩ := Quotient.exact (Quotient.out_eq (q x)).symm
    exact ⟨(q x,h),eq⟩

omit [MulAction H U] in
theorem regular_actions_intertwine {V : Type} [Finite U] [Finite V]
    (ρ : H →* Equiv.Perm U) (σ : H →* Equiv.Perm V) (same : ρ.ker = σ.ker)
    (freeρ : ∀ h x, ρ h x = x → ρ h = 1) (freeσ : ∀ h x, σ h x = x → σ h = 1)
    (degree : Nat.card U = Nat.card V) :
    ∃ e : U ≃ V, ∀ h x, e (ρ h x) = σ h (e x) := by
  let J := H ⧸ ρ.ker
  let q := QuotientGroup.mk' ρ.ker
  let ρ' : J →* Equiv.Perm U := QuotientGroup.kerLift ρ
  let σ' : J →* Equiv.Perm V := QuotientGroup.lift ρ.ker σ (fun x hx => by
    have member : x ∈ σ.ker := same ▸ hx
    exact member)
  let _ : Finite J := inferInstanceAs (Finite (H ⧸ ρ.ker))
  let _ : MulAction J U := MulAction.compHom U ρ'
  let _ : MulAction J V := MulAction.compHom V σ'
  have ufree (g : J) (x : U) (fixed : g • x = x) : g = 1 := by
    obtain ⟨h,rfl⟩ := QuotientGroup.mk'_surjective ρ.ker g
    exact (QuotientGroup.eq_one_iff h).mpr (freeρ h x fixed)
  have vfree (g : J) (x : V) (fixed : g • x = x) : g = 1 := by
    obtain ⟨h,rfl⟩ := QuotientGroup.mk'_surjective ρ.ker g
    have eq : h ∈ σ.ker := freeσ h x fixed
    exact (QuotientGroup.eq_one_iff h).mpr (same.symm ▸ eq)
  let l := freeOrbitCoordinates ufree
  let r := freeOrbitCoordinates vfree
  have equal_degree : Nat.card (Orbit J U) = Nat.card (Orbit J V) := by
    have left := Nat.card_congr l
    have right := Nat.card_congr r
    rw [Nat.card_prod] at left right
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (left.trans (degree.trans right.symm))
  obtain ⟨e⟩ := Finite.card_eq.mp equal_degree
  let d := l.symm.trans ((Equiv.prodCongr e (Equiv.refl J)).trans r)
  refine ⟨d,?_⟩
  intro h x
  obtain ⟨⟨i,j⟩,rfl⟩ := l.surjective x
  have read (k : J) : d (l (i,k)) = r (e i,k) := by simp [d]
  have left : ρ h (l (i,j)) = l (i,q h*j) := by
    change (ρ' (q h)) (j • i.out) = (q h*j) • i.out
    exact (mul_smul (q h) j i.out).symm
  have right : σ h (r (e i,j)) = r (e i,q h*j) := by
    change (σ' (q h)) (j • (e i).out) = (q h*j) • (e i).out
    exact (mul_smul (q h) j (e i).out).symm
  rw [left,read,read,right]

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling.regular_actions_intertwine

import WellNestedWordProblem.MalnormalSpecialQuotients.RegularSheetActions

/-! A prescribed edge matching on unions of full regular sheet
orbits extends to all sheets. The unused sheets still have
the same degree and the edge action has a common kernel. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

noncomputable section

variable {H U V : Type} [Group H]

private def restrictSheetPerm {Z : Type} (ρ : H→*Equiv.Perm Z) (C : Set Z)
    (keeps : ∀ h x,ρ h x∈C ↔ x∈C) : H→*Equiv.Perm C where
  toFun h := (ρ h).subtypePerm (keeps h)
  map_one' := Equiv.ext (fun x=>Subtype.ext (by simp))
  map_mul' h k := Equiv.ext (fun x=>Subtype.ext (by
    change ρ (h*k) x.val=ρ h (ρ k x.val)
    simp only [map_mul,Equiv.Perm.mul_apply]))

theorem regular_actions_extend_partial_pairing [Finite U] [Finite V]
    (ρ : H→*Equiv.Perm U) (σ : H→*Equiv.Perm V) (same : ρ.ker=σ.ker)
    (freeρ : ∀ h x,ρ h x=x→ρ h=1) (freeσ : ∀ h x,σ h x=x→σ h=1)
    (degree : Nat.card U=Nat.card V)
    (C : Set U) (D : Set V) (e : C≃D)
    (keepsC : ∀ h x,ρ h x∈C ↔ x∈C) (keepsD : ∀ h x,σ h x∈D ↔ x∈D)
    (agrees : ∀ (h : H) (x : C), (e ⟨ρ h x.val,(keepsC h x.val).mpr x.property⟩).val=σ h (e x).val) :
    ∃ t : U≃V,(∀ h x,t (ρ h x)=σ h (t x)) ∧ ∀ x : C,t x.val=(e x).val := by
  classical
  let c := Equiv.Set.sumCompl C
  let d := Equiv.Set.sumCompl D
  have remaining : Nat.card (Cᶜ : Set U)=Nat.card (Dᶜ : Set V) := by
    have left := Nat.card_congr c
    have right := Nat.card_congr d
    rw [Nat.card_sum] at left right
    have eq := Nat.card_congr e
    exact Nat.add_left_cancel (by simpa only [eq] using left.trans (degree.trans right.symm))
  let ρ' := restrictSheetPerm ρ (Cᶜ : Set U) (fun h x=>not_congr (keepsC h x))
  let σ' := restrictSheetPerm σ (Dᶜ : Set V) (fun h x=>not_congr (keepsD h x))
  have freeρ' (h : H) (x : (Cᶜ : Set U)) (fix : ρ' h x=x) : ρ' h=1 := by
    have one := freeρ h x.val (congrArg Subtype.val fix)
    exact Equiv.ext (fun y=>Subtype.ext (by change ρ h y.val=y.val;rw [one];rfl))
  have freeσ' (h : H) (x : (Dᶜ : Set V)) (fix : σ' h x=x) : σ' h=1 := by
    have one := freeσ h x.val (congrArg Subtype.val fix)
    exact Equiv.ext (fun y=>Subtype.ext (by change σ h y.val=y.val;rw [one];rfl))
  have sameRemaining : ρ'.ker=σ'.ker := by
    obtain ⟨e'⟩ := Finite.card_eq.mp remaining
    ext h
    change ρ' h=1 ↔ σ' h=1
    by_cases existsC : Nonempty (Cᶜ : Set U)
    · let x := Classical.choice existsC
      let y := e' x
      have readC : ρ' h=1 ↔ h∈ρ.ker := by
        constructor
        · intro eq
          exact freeρ h x.val (congrArg (fun p : Equiv.Perm (Cᶜ : Set U)=> (p x).val) eq)
        · intro eq
          exact Equiv.ext (fun z=>Subtype.ext (by change ρ h z.val=z.val;rw [show ρ h=1 from eq];rfl))
      have readD : σ' h=1 ↔ h∈σ.ker := by
        constructor
        · intro eq
          exact freeσ h y.val (congrArg (fun p : Equiv.Perm (Dᶜ : Set V)=> (p y).val) eq)
        · intro eq
          exact Equiv.ext (fun z=>Subtype.ext (by change σ h z.val=z.val;rw [show σ h=1 from eq];rfl))
      rw [readC,readD,same]
    · refine ⟨fun _=>Equiv.ext (fun y=>(existsC ⟨e'.symm y⟩).elim),
        fun _=>Equiv.ext (fun x=>(existsC ⟨x⟩).elim)⟩
  obtain ⟨u,valid⟩ := regular_actions_intertwine ρ' σ' sameRemaining freeρ' freeσ' remaining
  let t := c.symm.trans ((Equiv.sumCongr e u).trans d)
  have left (x : C) : t x.val=(e x).val := by
    simp [t,c,d]
  have right (x : (Cᶜ : Set U)) : t x.val=(u x).val := by
    simp [t,c,d]
  refine ⟨t,?_,left⟩
  intro h x
  by_cases inside : x∈C
  · let y : C := ⟨x,inside⟩
    exact (left ⟨ρ h x,(keepsC h x).mpr inside⟩).trans ((agrees h y).trans (congrArg (σ h) (left y).symm))
  · let y : (Cᶜ : Set U) := ⟨x,inside⟩
    calc
      t (ρ h x)=(u (ρ' h y)).val := right (ρ' h y)
      _=(σ' h (u y)).val := congrArg Subtype.val (valid h y)
      _=σ h (t x) := congrArg (σ h) (right y).symm

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling.regular_actions_extend_partial_pairing

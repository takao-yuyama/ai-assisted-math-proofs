import WellNestedWordProblem.CubicalGeometry.RegularBoundaryPairing

/-! Equivariant integer weights allocate sheets of each type.
Taking a regular factor makes vertex stabilizers act freely;
taking a common multiple keeps the total degree and every type
multiplicity scaled by the same amount at every vertex orbit. -/
namespace WellNestedWordProblem.CubicalGeometry.Gluing

open scoped BigOperators
noncomputable section

variable {S T : Type}

def WeightedCopies (weight : T→ℕ) := {a : T×ℕ // a.2 < weight a.1}

def weightedCopiesEquiv (weight : T→ℕ) : WeightedCopies weight ≃ ((t : T) × Fin (weight t)) where
  toFun a := ⟨a.val.1,a.val.2,a.property⟩
  invFun a := ⟨(a.1,a.2.val),a.2.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFiniteWeightedCopiesOfFintype [Fintype T] (weight : T→ℕ) : Finite (WeightedCopies weight) :=
  Finite.of_equiv _ (weightedCopiesEquiv weight).symm

theorem weighted_copies_card [Fintype T] (weight : T→ℕ) :
    Nat.card (WeightedCopies weight)=∑ t,weight t := by
  rw [Nat.card_congr (weightedCopiesEquiv weight),Nat.card_eq_fintype_card,Fintype.card_sigma]
  simp

variable [Group S] [MulAction S T]

@[instance_reducible] def weightedCopiesAction (weight : T→ℕ) (stable : ∀ (g : S) t,weight (g • t)=weight t) :
    MulAction S (WeightedCopies weight) where
  smul g a := ⟨(g • a.val.1,a.val.2),by simpa only [stable] using a.property⟩
  one_smul a := Subtype.ext (Prod.ext (one_smul S a.val.1) rfl)
  mul_smul g h a := Subtype.ext (Prod.ext (mul_smul g h a.val.1) rfl)

@[instance_reducible] def regularWeightedCopiesAction (weight : T→ℕ) (stable : ∀ (g : S) t,weight (g • t)=weight t)
    (m : ℕ) : MulAction S (S × WeightedCopies weight × Fin m) :=
  let _ := weightedCopiesAction weight stable
  { smul := fun g a=>(g*a.1,g • a.2.1,a.2.2)
    one_smul := fun a=>Prod.ext (one_mul a.1) (Prod.ext (one_smul _ _) rfl)
    mul_smul := fun g h a=>Prod.ext (mul_assoc g h a.1) (Prod.ext (mul_smul _ _ _) rfl) }

private def regularWeightedTypeFiber (w : T→ℕ) (m : ℕ) (t : T) :
    {a : S × WeightedCopies w × Fin m // a.2.1.val.1=t} ≃ S × Fin (w t) × Fin m where
  toFun a := (a.val.1,⟨a.val.2.1.val.2,by
    have same := congrArg w a.property
    exact Eq.mp (congrArg (fun n : ℕ=>a.val.2.1.val.2<n) same) a.val.2.1.property⟩,a.val.2.2)
  invFun a := ⟨(a.1,⟨(t,a.2.1.val),a.2.1.isLt⟩,a.2.2),rfl⟩
  left_inv a := Subtype.ext (Prod.ext rfl (Prod.ext (Subtype.ext (Prod.ext a.property.symm rfl)) rfl))
  right_inv _ := rfl

theorem common_degree_free_weighted_actions {I : Type} [Fintype I]
    {H T : I→Type} [∀ i,Group (H i)] [∀ i,Finite (H i)] [∀ i,Fintype (T i)]
    [∀ i,MulAction (H i) (T i)]
    (weight : ∀ i,T i→ℕ) (stable : ∀ i (g : H i) t,weight i (g • t)=weight i t)
    (d : ℕ) (total : ∀ i,∑ t,weight i t=d) :
    ∃ m : ℕ,0<m ∧ ∃ ρ : ∀ i,H i→*Equiv.Perm (Fin (m*d)),
      ∃ label : ∀ i,Fin (m*d)→T i,
        (∀ i g a,label i (ρ i g a)=g • label i a) ∧
        (∀ i g a,ρ i g a=a → g=1) ∧
        ∀ i t,Nat.card {a : Fin (m*d) // label i a=t}=m*weight i t := by
  classical
  obtain ⟨m,positive,copies,balance⟩ :=
    common_positive_cover_degree (fun i=>Nat.card (H i)) (fun _=>Nat.card_pos)
  let Pack (i : I) := H i × WeightedCopies (weight i) × Fin (copies i)
  let _ (i : I) : MulAction (H i) (Pack i) := regularWeightedCopiesAction (weight i) (stable i) (copies i)
  have card (i : I) : Nat.card (Pack i)=Nat.card (Fin (m*d)) := by
    change Nat.card (H i × WeightedCopies (weight i) × Fin (copies i))=Nat.card (Fin (m*d))
    rw [Nat.card_prod,Nat.card_prod,weighted_copies_card,total,Nat.card_fin,Nat.card_fin]
    rw [←(balance i).2]
    ac_rfl
  let e (i : I) : Pack i ≃ Fin (m*d) := (Finite.card_eq.mp (card i)).some
  let ρ (i : I) : H i→*Equiv.Perm (Fin (m*d)) :=
    (e i).permCongrHom.toMonoidHom.comp (MulAction.toPermHom (H i) (Pack i))
  let kind (i : I) (a : Pack i) : T i := a.2.1.val.1
  let label (i : I) (t : Fin (m*d)) := kind i ((e i).symm t)
  have action (i : I) (g : H i) (a : Pack i) : ρ i g (e i a)=e i (g • a) := by
    change e i (g • (e i).symm (e i a))=e i (g • a)
    rw [(e i).symm_apply_apply]
  refine ⟨m,positive,ρ,label,?_,?_,?_⟩
  · intro i g t
    obtain ⟨a,rfl⟩ := (e i).surjective t
    rw [action]
    change kind i ((e i).symm (e i (g • a))) = g • kind i ((e i).symm (e i a))
    rw [(e i).symm_apply_apply,(e i).symm_apply_apply]
    rfl
  · intro i g t fixes
    obtain ⟨a,rfl⟩ := (e i).surjective t
    rw [action] at fixes
    have first : g*a.1=a.1 := congrArg Prod.fst ((e i).injective fixes)
    exact (mul_right_cancel (first.trans (one_mul a.1).symm))
  · intro i t
    let transport : {a : Fin (m*d) // label i a=t} ≃ {a : Pack i // kind i a=t} :=
      Equiv.subtypeEquiv (e i).symm (fun _=>Iff.rfl)
    rw [Nat.card_congr (transport.trans (regularWeightedTypeFiber (S:=H i) _ _ _)),
      Nat.card_prod,Nat.card_prod,Nat.card_fin,Nat.card_fin,←(balance i).2]
    ac_rfl

end
end WellNestedWordProblem.CubicalGeometry.Gluing

#print axioms WellNestedWordProblem.CubicalGeometry.Gluing.common_degree_free_weighted_actions

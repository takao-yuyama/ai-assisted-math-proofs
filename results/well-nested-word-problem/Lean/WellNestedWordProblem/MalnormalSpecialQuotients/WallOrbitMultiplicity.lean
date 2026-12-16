import WellNestedWordProblem.MalnormalSpecialQuotients.ProperOrbitBankIntersections
import WellNestedWordProblem.CubicalGeometry.TransportedCoverKernels

/-! A nonempty wall support with finite orbits under its given
wall group controls the index in the full stabilizer. Thus an
equivariant marking by these walls has bounded multiplicity
when the marking forgets the auxiliary wall labels. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

noncomputable section

variable {G V : Type} [Group G] [MulAction G V]

theorem finite_index_in_preserving_group_of_nonempty_bank
    {P Q : Subgroup G} (sub : P≤Q) {S : Set V}
    (bank : HasOrbitBank P S) (preserves : ∀ (g : Q) {x : V},x∈S → g.val • x∈S)
    (nonempty : S.Nonempty) (proper : ∀ v : V, Finite (MulAction.stabilizer G v)) :
    (P.subgroupOf Q).FiniteIndex := by
  classical
  obtain ⟨I,finiteI,representative,read⟩ := bank
  obtain ⟨x,inS⟩ := nonempty
  let _ : Finite I := finiteI
  let R := P.subgroupOf Q
  let Move (i : I) := {g : Q // g.val • x=representative i}
  have small (i : I) : Finite {g : G // g • x=representative i} :=
    (WellNestedWordProblem.CubicalGeometry.LinkOrbit.finite_transporters x (representative i) (proper x)).to_subtype
  have quotientFinite : Finite (Q ⧸ R) := by
    let _ (i : I) : Finite {g : G // g • x=representative i} := small i
    let _ (i : I) : Finite (Move i) :=
      Finite.of_injective (fun g : Move i =>
        (⟨g.val.val,g.property⟩ : {g : G // g • x=representative i}))
        (fun a b eq=>Subtype.ext (Subtype.ext (congrArg (fun w : {g : G // g • x=representative i}=>w.val) eq)))
    apply Finite.of_surjective (fun q : Σ i : I, Move i => (QuotientGroup.mk q.2.val⁻¹ : Q ⧸ R))
    intro q
    obtain ⟨g,rfl⟩ := Quotient.mk_surjective q
    obtain ⟨i,h,found⟩ := read.symm ▸ preserves g⁻¹ inS
    let k : Q := ⟨h.val,sub h.property⟩
    have move : (k⁻¹*g⁻¹).val • x=representative i := by
      change (h.val⁻¹*g.val⁻¹) • x=representative i
      change h.val • representative i = g.val⁻¹ • x at found
      rw [mul_smul,←found,inv_smul_smul]
    refine ⟨⟨i,⟨k⁻¹*g⁻¹,move⟩⟩,?_⟩
    change (QuotientGroup.mk (k⁻¹*g⁻¹)⁻¹ : Q ⧸ R)=QuotientGroup.mk g
    rw [mul_inv_rev,inv_inv,inv_inv]
    apply QuotientGroup.eq.mpr
    rw [mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one]
    exact P.inv_mem h.property
  exact Subgroup.finiteIndex_iff_finite_quotient.mpr quotientFinite

variable {W K : Type} [MulAction G W] [MulAction G K]

theorem finite_equivariant_fiber_from_relative_indices (f : W → K)
    (moves : ∀ (g : G) w,f (g • w)=g • f w)
    (reps : List W) (cover : ∀ w : W,∃ r∈reps,∃ g : G,g • r=w)
    (index : ∀ w : W,((MulAction.stabilizer G w).subgroupOf
      (MulAction.stabilizer G (f w))).FiniteIndex) (k : K) : Finite {w : W // f w=k} := by
  classical
  let R := {r : W // r ∈ reps ∧ ∃ w : W, f w=k ∧ w∈MulAction.orbit G r}
  let _ : Finite R := ((reps.toFinset.finite_toSet).subset (show
    {r : W | r ∈ reps ∧ ∃ w : W, f w=k ∧ w∈MulAction.orbit G r}⊆↑reps.toFinset
    from fun _ h=>List.mem_toFinset.mpr h.1)).to_subtype
  let H := MulAction.stabilizer G k
  let r (i : R) := i.property.2.choose
  have target (i : R) : f (r i)=k := i.property.2.choose_spec.1
  have same (i : R) : MulAction.stabilizer H (r i)=(MulAction.stabilizer G (r i)).subgroupOf H := by
    ext g
    rfl
  let _ (i : R) : (MulAction.stabilizer H (r i)).FiniteIndex := by
    rw [same]
    have t := index (r i)
    rw [target] at t
    exact t
  let _ (i : R) : Finite (MulAction.orbit H (r i)) :=
    Finite.of_equiv _ (MulAction.orbitEquivQuotientStabilizer H (r i)).symm
  let point (i : R) (x : MulAction.orbit H (r i)) : {w : W // f w=k} := ⟨x.val,by
    obtain ⟨h,read⟩ := x.property
    rw [←read]
    change f (h.val • r i)=k
    rw [moves,target]
    exact h.property⟩
  apply Finite.of_surjective (fun data : Σ i : R,MulAction.orbit H (r i) => point data.1 data.2)
  intro w
  obtain ⟨a,inList,g,eq⟩ := cover w.val
  let i : R := ⟨a,inList,w.val,w.property,g,eq⟩
  obtain ⟨b,read⟩ := i.property.2.choose_spec.2
  have newTarget : (g*b⁻¹) • r i=w.val := by
    rw [mul_smul]
    rw [←show b • a=r i from read,inv_smul_smul,eq]
  have fixes : (g*b⁻¹) • k=k := by
    rw [←target i,←moves,newTarget,w.property,target]
  exact ⟨⟨i,w.val,⟨⟨g*b⁻¹,fixes⟩,newTarget⟩⟩,Subtype.ext rfl⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.finite_index_in_preserving_group_of_nonempty_bank
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.finite_equivariant_fiber_from_relative_indices

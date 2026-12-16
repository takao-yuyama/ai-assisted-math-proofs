import WellNestedWordProblem.MalnormalSpecialQuotients.CoreCollarCosetReads

/-! Exact traces and rigidity of the selected incidence orbits
make a finite coset observation detect the common normal-kernel
orbits along every boundary. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

noncomputable section

variable {A V Z I : Type} [Group A] [MulAction A V] [MulAction A Z]
variable (z : Z) (N U : Subgroup A) [N.Normal] (r : I → V)

theorem exact_core_coset_observation_sees_normal_orbits
    (contains : MulAction.stabilizer A z ≤ U)
    (rigid : ∀ i j (g : A), g ∈ U → g • r i = r j → i=j)
    (trace : ∀ i, let P := MulAction.stabilizer A (r i)
      U.comap P.subtype = (MulAction.stabilizer A z).comap P.subtype ⊔ N.comap P.subtype)
    (d : V) (p q : A)
    (pBank : ∃ (i : I) (h : MulAction.stabilizer A z), h.val • r i = p⁻¹ • d)
    (qBank : ∃ (i : I) (h : MulAction.stabilizer A z), h.val • r i = q⁻¹ • d) :
    (QuotientGroup.mk p : A ⧸ U) = QuotientGroup.mk q ↔
      ∃ k : A, k ∈ N ∧ k • d=d ∧ k • (p • z)=q • z := by
  obtain ⟨i,h,atP⟩ := pBank
  let a : A := p*h.val
  have aD : a • r i=d := by rw [show a=p*h.val from rfl,mul_smul,atP,smul_inv_smul]
  constructor
  · intro eq
    obtain ⟨j,t,atQ⟩ := qBank
    let b : A := q*t.val
    have bD : b • r j=d := by rw [show b=q*t.val from rfl,mul_smul,atQ,smul_inv_smul]
    have keep : a⁻¹*b∈U := by
      change (p*h.val)⁻¹*(q*t.val)∈U
      rw [show (p*h.val)⁻¹*(q*t.val)=h.val⁻¹*(p⁻¹*q)*t.val by group]
      exact U.mul_mem (U.mul_mem (U.inv_mem (contains h.property)) (QuotientGroup.eq.mp eq)) (contains t.property)
    have incidence : (a⁻¹*b) • r j = r i := by
      rw [mul_smul,bD,←aD,inv_smul_smul]
    have same := rigid j i (a⁻¹*b) keep incidence
    subst i
    let P := MulAction.stabilizer A (r j)
    let g : P := ⟨a⁻¹*b,incidence⟩
    have member : g ∈ (MulAction.stabilizer A z).comap P.subtype ⊔ N.comap P.subtype := by
      rw [←trace j]
      exact keep
    let _ : (N.comap P.subtype).Normal := inferInstance
    rw [sup_comm] at member
    obtain ⟨u,inU,v,inN,val⟩ := Subgroup.mem_sup_of_normal_left.mp member
    have reassemble : a*u.val*v.val=b := by
      have value := congrArg Subtype.val val
      change u.val*v.val=a⁻¹*b at value
      rw [mul_assoc,value,mul_inv_cancel_left]
    let k := a*u.val*a⁻¹
    refine ⟨k, ‹N.Normal›.conj_mem u.val inU a, ?_, ?_⟩
    · change (a*u.val*a⁻¹) • d=d
      rw [mul_smul,mul_smul,←aD,inv_smul_smul,show u.val • r j=r j from u.property]
    · have aZ : a • z=p • z := by rw [show a=p*h.val from rfl,mul_smul,show h.val • z=z from h.property]
      have bZ : b • z=q • z := by rw [show b=q*t.val from rfl,mul_smul,show t.val • z=z from t.property]
      have shift : (a*u.val) • z=b • z := by
        rw [←reassemble,mul_smul (a*u.val) v.val z,show v.val • z=z from inN]
      change (a*u.val*a⁻¹) • (p • z)=q • z
      rwa [←aZ,mul_smul,inv_smul_smul,shift]
  · rintro ⟨k,inN,fix,move⟩
    let P := MulAction.stabilizer A (r i)
    let g : P := ⟨a⁻¹*k*a, by
      change (a⁻¹*k*a) • r i=r i
      rw [mul_smul,mul_smul,aD,fix,←aD,inv_smul_smul]⟩
    have gN : g ∈ N.comap P.subtype := by
      change a⁻¹*k*a∈N
      simpa only [inv_inv] using ‹N.Normal›.conj_mem k inN a⁻¹
    have gU : g.val∈U := by
      change g ∈ U.comap P.subtype
      rw [trace i]
      exact (le_sup_right : N.comap P.subtype ≤
        (MulAction.stabilizer A z).comap P.subtype ⊔ N.comap P.subtype) gN
    have kU : p⁻¹*k*p∈U := by
      have eq : p⁻¹*k*p=h.val*g.val*h.val⁻¹ := by dsimp [g,a]; group
      rw [eq]
      exact U.mul_mem (U.mul_mem (contains h.property) gU) (U.inv_mem (contains h.property))
    have same : p⁻¹*k⁻¹*q ∈ MulAction.stabilizer A z := by
      change (p⁻¹*k⁻¹*q) • z=z
      rw [mul_smul,mul_smul,←move,inv_smul_smul,inv_smul_smul]
    apply QuotientGroup.eq.mpr
    rw [show p⁻¹*q=(p⁻¹*k*p)*(p⁻¹*k⁻¹*q) by group]
    exact U.mul_mem kU (contains same)


theorem finite_core_observation_fibers_along_boundary
    (z : I → Z) (L : I → Subgroup A) (cover : ∀ x : Z, ∃ (i : I) (a : A), a • z i=x)
    (distinct : ∀ i j (a : A), a • z i=z j → i=j)
    (contains : ∀ i, MulAction.stabilizer A (z i) ≤ L i)
    (N : Subgroup A) [N.Normal] (d : V) (visible : Z → Prop)
    (readings : ∀ i (a b : A), visible (a • z i) → visible (b • z i) →
      ((QuotientGroup.mk a : A ⧸ L i)=QuotientGroup.mk b ↔
        ∃ k : A, k∈N ∧ k • d=d ∧ k • (a • z i)=b • z i))
    {x y : Z} (atX : visible x) (atY : visible y) :
    cosetCoreObservation z L cover x = cosetCoreObservation z L cover y ↔
      ∃ k : A, k∈N ∧ k • d=d ∧ k • x=y := by
  obtain ⟨i,a,rfl⟩ := cover x
  obtain ⟨j,b,rfl⟩ := cover y
  rw [coset_core_observation_at_representative z L cover distinct contains,
    coset_core_observation_at_representative z L cover distinct contains]
  constructor
  · intro eq
    have tags : i=j := congrArg Sigma.fst eq
    subst j
    exact (readings i a b atX atY).mp (eq_of_heq (Sigma.mk.inj_iff.mp eq).2)
  · rintro ⟨k,inN,atD,eq⟩
    have same : i=j := distinct i j (b⁻¹*k*a) (by rw [mul_smul,mul_smul,eq,inv_smul_smul])
    subst j
    exact congrArg (Sigma.mk i) ((readings i a b atX atY).mpr ⟨k,inN,atD,eq⟩)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling.exact_core_coset_observation_sees_normal_orbits

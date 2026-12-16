import WellNestedWordProblem.MalnormalSpecialQuotients.HybridTranslatedSupports

/-! Once walls on the two collars have the same marked
stabilizers, their cosets give a common wall index. If the two
extensions agree with the same edge-group cut outside their
respective supports, the hybrid has locally finite separation. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open scoped Pointwise
noncomputable section

variable {G X : Type} [Group G] [MulAction G X]

def translatedWallSide (K : Subgroup G) (side : X→Bool)
    (stable : ∀ g∈K,∀ x,side (g • x)=side x) : G⧸K→X→Bool :=
  Quotient.lift (fun g x=>side (g⁻¹ • x)) (by
    intro g h eq
    have inside : g⁻¹*h∈K := QuotientGroup.leftRel_apply.mp eq
    funext x
    have reads := stable (g⁻¹*h)⁻¹ (K.inv_mem inside) (g⁻¹ • x)
    rw [←mul_smul,mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one] at reads
    exact reads.symm)

theorem translated_wall_side_at_coset (K : Subgroup G) (side : X→Bool)
    (stable : ∀ g∈K,∀ x,side (g • x)=side x) (g : G) (x : X) :
    translatedWallSide K side stable (QuotientGroup.mk g) x=side (g⁻¹ • x) := rfl

theorem translated_wall_side_equivariant (K : Subgroup G) (side : X→Bool)
    (stable : ∀ g∈K,∀ x,side (g • x)=side x) (a : G) (q : G⧸K) (x : X) :
    translatedWallSide K side stable (a • q) (a • x)=translatedWallSide K side stable q x := by
  obtain ⟨g,rfl⟩ := Quotient.mk_surjective q
  change side ((a*g)⁻¹ • (a • x))=side (g⁻¹ • x)
  rw [mul_inv_rev,mul_smul,inv_smul_smul]

theorem hybrid_paired_wall_disagreements_finite
    {Y I : Type} [MulAction G Y] [Finite I] (K : I→Subgroup G)
    (left : I→X→Bool) (right : I→Y→Bool)
    (leftStable : ∀ i g, g∈K i → ∀x,left i (g • x)=left i x)
    (rightStable : ∀ i g, g∈K i → ∀y,right i (g • y)=right i y)
    (leftSupport : I→Set X) (rightSupport : I→Set Y)
    (leftBank : ∀ i,WellNestedWordProblem.MalnormalSpecialQuotients.HasOrbitBank (K i) (leftSupport i))
    (rightBank : ∀ i,WellNestedWordProblem.MalnormalSpecialQuotients.HasOrbitBank (K i) (rightSupport i))
    (leftProper : ∀ x : X,Finite (MulAction.stabilizer G x))
    (rightProper : ∀ y : Y,Finite (MulAction.stabilizer G y))
    (oX : X) (oY : Y) (intrinsic : I→G→Bool)
    (agreesX : ∀ i g,g • oX∉leftSupport i → left i (g • oX)=intrinsic i g)
    (agreesY : ∀ i g,g • oY∉rightSupport i → right i (g • oY)=intrinsic i g)
    (a : G) :
    {p : (i : I)×(G⧸K i) |
      translatedWallSide (K p.1) (left p.1) (leftStable p.1) p.2 (a • oX)≠
      translatedWallSide (K p.1) (right p.1) (rightStable p.1) p.2 (a • oY)}.Finite := by
  have lfin := finite_translated_supports_for_finite_wall_orbits leftProper K leftSupport leftBank (a • oX)
  have rfin := finite_translated_supports_for_finite_wall_orbits rightProper K rightSupport rightBank (a • oY)
  apply (lfin.union rfin).subset
  rintro ⟨i,q⟩ different
  obtain ⟨g,rfl⟩ := Quotient.mk_surjective q
  by_cases nearX : g⁻¹ • (a • oX)∈leftSupport i
  · exact .inl ⟨g⁻¹ • (a • oX),nearX,smul_inv_smul g (a • oX)⟩
  · by_cases nearY : g⁻¹ • (a • oY)∈rightSupport i
    · exact .inr ⟨g⁻¹ • (a • oY),nearY,smul_inv_smul g (a • oY)⟩
    · change left i (g⁻¹ • (a • oX))≠right i (g⁻¹ • (a • oY)) at different
      simp only [←mul_smul] at nearX nearY different
      exact (different ((agreesX i _ nearX).trans (agreesY i _ nearY).symm)).elim

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.hybrid_paired_wall_disagreements_finite

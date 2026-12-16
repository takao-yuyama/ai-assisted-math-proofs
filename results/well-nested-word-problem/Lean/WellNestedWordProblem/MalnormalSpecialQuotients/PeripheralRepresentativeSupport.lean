import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinPeripheralSupportsAction

/-! The coordinate description of a peripheral support can use
any representative of its coset. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.Development

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.CubicalGeometry.Depth
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup
noncomputable section

variable {G L V I : Type} [Group G] {E : L → L → Prop} {X : Local E V} {o : V}
variable (e : G ≃* loops X o) (P : I → Subgroup G) {Z : I → Peripheral X} (p : PeripheralFrame X o Z)

theorem peripheral_coordinates_of_representative
    (based : ∀ i, p.basedLoops i = (P i).map (inclusion X o e))
    (c : Coset P) (g : G) (tag : representative P c.label g = c) :
    Subtype.val '' peripheralSupport X o e P Z p c =
      ((inclusion X o e g * p.offset c.label) * ·) '' sites (Z c.label).Y (p c.label) := by
  let a := c.coset.out
  let U := p.offset c.label
  let φ := inclusion X o e
  have eq : (QuotientGroup.mk a : G ⧸ P c.label) = QuotientGroup.mk g :=
    (coset_mk_inj P c.label (tag.trans (own_rep P c).symm)).symm
  let h := a⁻¹*g
  have mem : h ∈ P c.label := QuotientGroup.eq.mp eq
  have map_mem : φ h ∈ p.basedLoops c.label :=
    (based c.label).symm ▸ Subgroup.mem_map_of_mem φ mem
  let k := U⁻¹*φ h*U
  have k_mem : k ∈ loops (Z c.label).Y (p c.label) := p.loop_of_based c.label map_mem
  have same : φ a*U*k = φ g*U := by
    have move : φ a*φ h = φ g := by rw [←map_mul,mul_inv_cancel_left a g]
    calc
      φ a*U*k = φ a*φ h*U := by dsimp only [k]; group
      _ = _ := by rw [move]
  ext x
  constructor
  · rintro ⟨v,⟨y,read⟩,rfl⟩
    obtain ⟨q,walk⟩ := y.property
    let k_path : Path (Z c.label).Y (p c.label) k (p c.label) := k_mem
    refine ⟨k⁻¹*y.val,⟨q,k_path.reverse.append walk⟩,?_⟩
    change φ a*U*y.val = v.val at read
    change φ g*U*(k⁻¹*y.val) = v.val
    calc
      φ g*U*(k⁻¹*y.val) = (φ a*U*k)*(k⁻¹*y.val) := congrArg (· * (k⁻¹*y.val)) same.symm
      _ = φ a*U*y.val := by group
      _ = _ := read
  · rintro ⟨y,⟨q,walk⟩,rfl⟩
    let k_path : Path (Z c.label).Y (p c.label) k (p c.label) := k_mem
    let z : sites (Z c.label).Y (p c.label) := ⟨k*y,q,k_path.append walk⟩
    let t : sites X o := ⟨_,_,(peripheral_start_route X o e p c).append ((Z c.label).map_path (k_path.append walk))⟩
    refine ⟨t,⟨z,rfl⟩,?_⟩
    change φ a*U*(k*y) = φ g*U*y
    rw [←mul_assoc,same]

end
end WellNestedWordProblem.MalnormalSpecialQuotients.Development

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Development.peripheral_coordinates_of_representative

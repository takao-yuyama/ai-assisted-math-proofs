import WellNestedWordProblem.MalnormalSpecialQuotients.VoltageWallTracks
import WellNestedWordProblem.MalnormalSpecialQuotients.PeripheralRelativeLabels

/-! A physical wall with two developed edge representatives has
one label in each finite voltage cover. Refining the voltage
quotient preserves that label under the covering map. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
noncomputable section
variable {L V Q Q' : Type} {E : L→L→Prop} [Group Q] [Group Q']
variable (X : Local E V) (ρ : Artin E→*Q)

theorem voltage_path_from_sheet (q : Q) {x y : V} {h : Artin E} (p : Path X x h y) :
    Path (finiteCover X ρ) (x,q) h (y,q*ρ h) := by
  induction p with
  | nil =>
    rw [map_one,mul_one]
    exact .nil _
  | plus a _ e ih =>
    apply ih.plus a
    apply lift_edge X ρ a _ _ e
    rw [map_mul,mul_assoc]
  | minus a _ e ih =>
    apply ih.minus a
    apply lift_edge X ρ a _ _ e
    rw [map_mul,map_inv]
    group

def voltageCoarsening (ρ' : Artin E→*Q') (π : Q→*Q')
    (commutes : ∀ g, π (ρ g)=ρ' g) : Peripheral (finiteCover X ρ') where
  W := V×Q
  Y := finiteCover X ρ
  vertex := fun w => (w.1,π w.2)
  map_edge := by
    intro a x y step
    apply lift_edge X ρ' a _ _ step.1
    rw [edge_value X ρ a step,map_mul,commutes]

theorem coarsening_wall_label [Finite V] (o : V) (ρ' : Artin E→*Q') (π : Q→*Q')
    (commutes : ∀ g, π (ρ g)=ρ' g) {a : L} (d : DevelopedEdge X o a) :
    mapWall (voltageCoarsening X ρ ρ' π commutes) (d.finiteWall ρ)=d.finiteWall ρ' := by
  apply congrArg (Quot.mk (opposite (finiteCover X ρ')))
  apply Subtype.ext
  exact Prod.ext rfl (Prod.ext (Prod.ext rfl (commutes _)) (Prod.ext rfl (commutes _)))

theorem same_physical_wall_gives_same_finite_wall [Finite V] [Finite Q] (o : V)
    {a : L} (u v : DevelopedEdge X o a)
    (equal : (QuotientGroup.mk u.initial.val : Index E a)=QuotientGroup.mk v.initial.val) :
    u.finiteWall ρ=v.finiteWall ρ := by
  let g := u.initial.val⁻¹*v.initial.val
  have inside : g∈linkGroup E a := QuotientGroup.eq.mp equal
  obtain ⟨h,reads⟩ := (show g∈(LabelRestriction.inclusion E (DoubleDot.link E a)).range
    from (LabelRestriction.range_eq (DoubleDot.link E a)).symm ▸ inside)
  have path : Path (finiteCover X ρ) (voltagePoint X o ρ u.initial) g
      (voltagePoint X o ρ v.initial) := by
    have walk := voltage_path_from_sheet X ρ (ρ u.initial.val)
      ((reaches X o u.initial).reverse.append (reaches X o v.initial))
    have phase : ρ u.initial.val * ρ g=ρ v.initial.val := by
      rw [←map_mul,show u.initial.val*g=v.initial.val by dsimp [g]; group]
    change Path (finiteCover X ρ) (voltagePoint X o ρ u.initial) g (proj X o v.initial,ρ v.initial.val)
    rw [←phase]
    exact walk
  refine (same_wall (finiteCover X ρ) a _ _).mpr ⟨h,?_⟩
  exact LabelRestriction.restrict_path (DoubleDot.link E a) (finiteCover X ρ) (reads.symm ▸ path)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.same_physical_wall_gives_same_finite_wall
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.coarsening_wall_label

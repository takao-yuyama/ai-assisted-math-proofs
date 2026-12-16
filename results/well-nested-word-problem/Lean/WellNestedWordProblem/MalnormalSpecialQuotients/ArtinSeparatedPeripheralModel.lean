import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinPhysicalWallSpread

/-! The same finite model supports the two separation scales needed
for a double-dot edge chamber: different cut components on a sheet
and different physical elevations of its next cutting hyperplane. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.CutLocal WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
noncomputable section

variable {L V I : Type} {E : L → L → Prop} [Fintype L] [Finite V] [Finite I]
variable {X : Local E V} (o : V) (P : I → Peripheral X) [∀ i,Finite (P i).W]

theorem separated_peripheral_model (ir : ∀ a,¬E a a) (wallScale chamberScale : ℕ) :
    ∃ N K M : FiniteIndexNormalSubgroup (Artin E),
      let π := QuotientGroup.mk' N.toSubgroup
      let ρ := QuotientGroup.mk' K.toSubgroup
      let τ := QuotientGroup.mk' M.toSubgroup
      let Y := finiteCover (finiteCover (finiteCover X π) ρ) τ
      let b : ((V × (Artin E ⧸ N.toSubgroup)) × (Artin E ⧸ K.toSubgroup)) ×
        (Artin E ⧸ M.toSubgroup) := (((o,1),1),1)
      let Z (i : I) := coverPeripheral τ (coverPeripheral ρ (coverPeripheral π (P i)))
      (loops Y b = ((loops X o ⊓ π.ker) ⊓ ρ.ker) ⊓ τ.ker) ∧
      WallOriginsSeparate Y b wallScale ∧
      (∀ (i : I) (x y : (Z i).W × Mask Y) (g : Artin E),
        Path (DoubleDot.Peripheral.elevation (Z i)) x g y →
        DoubleDot.Peripheral.image (Z i) x = DoubleDot.Peripheral.image (Z i) y → x = y) ∧
      ∀ (C : Set (Hyperplane Y)) (t : Mask Y) (k j : live Y b C t), k ≠ j →
        ∀ x ∈ block Y b C k.val, ∀ y ∈ block Y b C j.val, chamberScale < dist E x.val y.val := by
  obtain ⟨N,wide⟩ := wall_origins_separate_in_cover X o wallScale
  let π := QuotientGroup.mk' N.toSubgroup
  let X₀ := finiteCover X π
  let Z₀ (i : I) := coverPeripheral π (P i)
  let _ (i : I) : Finite (Z₀ i).W := inferInstanceAs (Finite ((P i).W × (Artin E ⧸ N.toSubgroup)))
  obtain ⟨K,M,group_,_,embed,spread⟩ := embedded_peripherals_and_separated_chambers (X := X₀) (o,1) Z₀ ir chamberScale
  let ρ := QuotientGroup.mk' K.toSubgroup
  let τ := QuotientGroup.mk' M.toSubgroup
  refine ⟨N,K,M,?_,?_,embed,spread⟩
  · exact group_.trans (congrArg (fun H : Subgroup (Artin E) => (H ⊓ ρ.ker) ⊓ τ.ker)
      (cover_loops_at (X := X) π o 1))
  · exact wall_origins_separate_refines (finiteCover X₀ ρ) τ ((o,1),1) 1 wallScale
      (wall_origins_separate_refines X₀ ρ (o,1) 1 wallScale wide)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.separated_peripheral_model

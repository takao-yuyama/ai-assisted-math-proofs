import WellNestedWordProblem.MalnormalSpecialQuotients.PeripheralFiniteCovers
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinChamberSheets
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotElevations

/-! A common refinement embeds every connected peripheral elevation
and separates all distinct chambers of each parity sheet. Both
requirements refer to the actual finite cover of the local model. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.CutLocal WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
noncomputable section

variable {L V Q : Type} {E : L → L → Prop} [Group Q] {X : Local E V}

/-- Lifting preserves the developed vertex set in Artin coordinates,
even when the finite model has more than one component. -/
theorem sites_finiteCover (π : Artin E →* Q) (o : V) (q : Q) :
    sites (finiteCover X π) (o,q) = sites X o := by
  ext g
  constructor
  · rintro ⟨v,p⟩
    exact ⟨v.1,(transfer X π p).1⟩
  · rintro ⟨v,p⟩
    exact ⟨(v,q*π g),cover_path_from π p q⟩

theorem coverPeripheral_injective_of_injective (π : Artin E →* Q) (P : Peripheral X)
    (embed : ∀ (x y : P.W) (g : Artin E), Path P.Y x g y → P.vertex x = P.vertex y → x = y)
    {x y : (coverPeripheral π P).W} {g : Artin E}
    (p : Path (coverPeripheral π P).Y x g y)
    (same : (coverPeripheral π P).vertex x = (coverPeripheral π P).vertex y) : x = y :=
  Prod.ext (embed x.1 y.1 g (transfer P.Y π p).1 (congrArg (fun z : V × Q => z.1) same))
    (congrArg (fun z : V × Q => z.2) same)

theorem double_dot_peripheral_injective (P : Peripheral X)
    (embed : ∀ (x y : P.W) (g : Artin E), Path P.Y x g y → P.vertex x = P.vertex y → x = y)
    {x y : P.W × Mask X} {g : Artin E}
    (p : Path (DoubleDot.Peripheral.elevation P) x g y)
    (same : DoubleDot.Peripheral.image P x = DoubleDot.Peripheral.image P y) : x = y :=
  Prod.ext (embed x.1 y.1 g (DoubleDot.Peripheral.downstairs P p)
      (congrArg (fun z : V × Mask X => z.1) same))
    (congrArg (fun z : V × Mask X => z.2) same)

variable {I : Type} [Finite I] [Fintype L] [Finite V] (o : V)
variable (P : I → Peripheral X) [∀ i, Finite (P i).W]

/-- Choose two successive normal label covers. Embeddedness holds
in the second cover and in its double-dot cover. At any peripheral
vertex the induced group is exactly the corresponding intersection. -/
theorem embedded_peripherals_and_separated_chambers (ir : ∀ a, ¬E a a) (R : ℕ) :
    ∃ N K : FiniteIndexNormalSubgroup (Artin E),
      let π := QuotientGroup.mk' N.toSubgroup
      let ρ := QuotientGroup.mk' K.toSubgroup
      let Y := finiteCover (finiteCover X π) ρ
      let b : (V × (Artin E ⧸ N.toSubgroup)) × (Artin E ⧸ K.toSubgroup) := ((o,1),1)
      let Z (i : I) := coverPeripheral ρ (coverPeripheral π (P i))
      (loops Y b = (loops X o ⊓ π.ker) ⊓ ρ.ker) ∧
      (∀ (i : I) (p : (P i).W) q s,
        loops (Z i).Y ((p,q),s) = (loops (P i).Y p ⊓ π.ker) ⊓ ρ.ker) ∧
      (∀ (i : I) (x y : (Z i).W × Mask Y) (g : Artin E),
        Path (DoubleDot.Peripheral.elevation (Z i)) x g y →
        DoubleDot.Peripheral.image (Z i) x = DoubleDot.Peripheral.image (Z i) y → x = y) ∧
      ∀ (C : Set (Hyperplane Y)) (t : Mask Y) (k j : live Y b C t), k ≠ j →
        ∀ x ∈ block Y b C k.val, ∀ y ∈ block Y b C j.val, R < dist E x.val y.val := by
  obtain ⟨N,embed⟩ := common_peripheral_cover P
  let π := QuotientGroup.mk' N.toSubgroup
  obtain ⟨K,apart⟩ := all_chambers (finiteCover X π) (o,1) ir R
  refine ⟨N,K,?_,?_,?_,apart⟩
  · rw [cover_loops_at,cover_loops_at]
  · intro i p q s
    let ρ := QuotientGroup.mk' K.toSubgroup
    change loops (finiteCover (finiteCover (P i).Y π) ρ) ((p,q),s) =
      (loops (P i).Y p ⊓ π.ker) ⊓ ρ.ker
    rw [cover_loops_at,cover_loops_at]
  · dsimp only
    intro i x y g path eq
    apply double_dot_peripheral_injective _ _ path eq
    intro u v k read same
    exact coverPeripheral_injective_of_injective _ _ (embed i) read same

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.sites_finiteCover
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.embedded_peripherals_and_separated_chambers

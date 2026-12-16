import WellNestedWordProblem.MalnormalSpecialQuotients.AlternatingCorridor
import WellNestedWordProblem.MalnormalSpecialQuotients.InducedElevationGeometry
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinSeparatedPeripheralModel
import WellNestedWordProblem.MalnormalSpecialQuotients.CosetAlmostMalnormal

/-! A single finite normal refinement realizes all of the distance
bounds used by the double-dot cuts, using the original coarse
intersection constants for its induced peripheral elevations. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.Cover WellNestedWordProblem.CubicalGeometry.Depth WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex
open MullerSchupp.GroupComparisons (GroupLaw)
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G L V I : Type} {E : L → L → Prop}

structure SeparatedGeometry [Group G] [Finite V] [Fintype L]
    (X : Local E V) (o : V) (e : G ≃* loops X o) (P : I → Subgroup G)
    (Z : I → Peripheral X) (p : PeripheralFrame X o Z) where
  delta : ℕ
  overlapSmall : ℕ
  overlapLarge : ℕ
  hyperbolic : Rips.FourPoint (metric X o) delta
  enough : 8*delta ≤ overlapSmall
  wallSeparation : WallOriginsSeparate X o (2*allowance delta 0 overlapSmall+max overlapLarge (3*delta))
  chamberSeparation : ∀ (D : Set (Hyperplane X)) (t : Mask X) (k j : CutLocal.live X o D t), k ≠ j →
    ∀ x ∈ CutLocal.block X o D k.val, ∀ y ∈ CutLocal.block X o D j.val,
      2*allowance delta 0 overlapSmall+max overlapLarge (3*delta) < dist E x.val y.val
  overlap₄ : ∀ r s : Coset P, r ≠ s →
    OverlapBound (metric X o) (peripheralSupport X o e P Z p r) (peripheralSupport X o e P Z p s)
      (4*delta) overlapSmall
  overlap₈ : ∀ r s : Coset P, r ≠ s →
    OverlapBound (metric X o) (peripheralSupport X o e P Z p r) (peripheralSupport X o e P Z p s)
      (8*delta) overlapLarge
  frameLoops : ∀ i, p.basedLoops i = (P i).map (inclusion X o e)
  peripheralConnected : ∀ i (x : (Z i).W), ∃ g, Path (Z i).Y (p i) g x
  superconvex : ∀ i, ContainsLines (metric X o) (p.support i)
  cosetsSeparated : ∀ r s : Coset P,
    Infinite (MulAction.stabilizer G r ⊓ MulAction.stabilizer G s : Subgroup G) → r = s
  parityEmbedding : ∀ (i : I) (x y : (Z i).W × Mask X) (g : Artin E),
    Path (DoubleDot.Peripheral.elevation (Z i)) x g y →
    DoubleDot.Peripheral.image (Z i) x = DoubleDot.Peripheral.image (Z i) y → x = y

variable {T : Type} [GroupLaw G] [Fintype I] [Fintype L] [Finite V]
variable {X : Local E V} {o : V} (e : G ≃* loops X o) (P : I → Subgroup G)
variable {Z : I → Peripheral X} (p : PeripheralFrame X o Z) [∀ i, Finite (Z i).W]
variable {ev : T → G}

set_option maxHeartbeats 1000000 in
theorem select_separated_geometric_cover (m : MullerSchupp.CenterGeometry.Marking ev) (C : ℕ)
    (hyp : Rips.FourPoint (metric X o) C) (ir : ∀ a, ¬E a a)
    (loops_at : ∀ i, p.basedLoops i = (P i).map (inclusion X o e))
    (super_ : ∀ i, ContainsLines (metric X o) (p.support i))
    (am : ∀ i j (g : G), Infinite (P i ⊓ (P j).map (MulAut.conj g).toMonoidHom :
      Subgroup G) → i = j ∧ g ∈ P i) :
    ∃ N₁ N₂ N₃ : FiniteIndexNormalSubgroup (Artin E),
      let π := QuotientGroup.mk' N₁.toSubgroup
      let ρ := QuotientGroup.mk' N₂.toSubgroup
      let τ := QuotientGroup.mk' N₃.toSubgroup
      let Y := tripleCover π ρ τ X
      let b := tripleFoot (Q := Artin E ⧸ N₁.toSubgroup) (R := Artin E ⧸ N₂.toSubgroup)
        (S := Artin E ⧸ N₃.toSubgroup) o
      let B := tripleCoverSubgroup π ρ τ X o e
      let e' := tripleCoverEquiv π ρ τ X o e
      let F := inducedElevation π ρ τ e P p
      let f := elevationFrame π ρ τ e P p
      Nonempty (SeparatedGeometry Y b e' (inducedPeripheral B P) F f) := by
  obtain ⟨M,overlap⟩ := peripheral_support_overlap X o e P Z p m loops_at am (4*C)
  obtain ⟨N,overlap'⟩ := peripheral_support_overlap X o e P Z p m loops_at am (8*C)
  let R := max (8*C) M
  let distance := 2*allowance C 0 R+max N (3*C)
  obtain ⟨N₁,N₂,N₃,_,walls,embed,chambers⟩ := separated_peripheral_model o Z ir distance distance
  let π := QuotientGroup.mk' N₁.toSubgroup
  let ρ := QuotientGroup.mk' N₂.toSubgroup
  let τ := QuotientGroup.mk' N₃.toSubgroup
  let B := tripleCoverSubgroup π ρ τ X o e
  refine ⟨N₁,N₂,N₃,⟨⟨C,R,N,cover_four_point π ρ τ C hyp,le_max_left _ _,walls,chambers,?_,?_,?_,?_,?_,?_,?_⟩⟩⟩
  · apply induced_support_overlap π ρ τ e P p loops_at (4*C) R
    intro u v diff x hx y hy
    exact (overlap u v diff x hx y hy).trans (le_max_right _ _)
  · exact induced_support_overlap π ρ τ e P p loops_at (8*C) N overlap'
  · exact induced_elevation_based_loops π ρ τ e P p loops_at
  · exact induced_elevation_connected π ρ τ e P p
  · exact induced_elevation_superconvex π ρ τ e P p super_
  · exact induced_cosets_separated B P (cosets_separated_of_almost_malnormal P am)
  · exact induced_parity_embedded π ρ τ e P p embed

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.select_separated_geometric_cover

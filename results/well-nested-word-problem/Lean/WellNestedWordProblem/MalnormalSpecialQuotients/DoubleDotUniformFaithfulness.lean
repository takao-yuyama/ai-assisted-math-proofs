import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotStageAmbientFaithful
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotStageQuasiconvex

/-! The geometric common-side theorem applies simultaneously to all
stages of a uniformly separated model. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.ChamberGluing WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.CubicalGeometry.Depth
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup
noncomputable section

variable {G L V I : Type} [GroupLaw G] [Fintype L] [Finite V]
variable {E : L → L → Prop} {X : Local E V} {o : V}
variable (Z : I → Peripheral X) (e : G ≃* loops X o) (P : I → Subgroup G)
variable (p : PeripheralFrame X o Z) [∀ i, Finite (Z i).W]

theorem uniform_overlap_faithful (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
    (loops_at : ∀ i,p.basedLoops i = (P i).map (inclusion X o e))
    (connected : ∀ i q, ∃ g,Path (Z i).Y (p i) g q)
    (C M : ℕ) (hyp : Rips.FourPoint (metric X o) C)
    (spread : ArtinWall.WallOriginsSeparate X o (2*allowance C 0 M+3*C))
    (chambers : ∀ (D : Finset (Hyperplane X)) (t : Mask X)
      (k j : CutLocal.live X o (D : Set (Hyperplane X)) t), k ≠ j →
      ∀ x ∈ CutLocal.block X o (D : Set (Hyperplane X)) k.val,
        ∀ y ∈ CutLocal.block X o (D : Set (Hyperplane X)) j.val,
          2*allowance C 0 M+3*C < dist E x.val y.val)
    (overlap : ∀ r s : Coset P, r ≠ s → OverlapBound (metric X o)
      (peripheralSupport X o e P Z p r) (peripheralSupport X o e P Z p s) (4*C) M) :
    OverlapFaithful Z o := by
  intro D t a fresh root start u
  exact common_side_faithful Z fresh e P p sy ir loops_at connected C M hyp spread
    (chambers D t) overlap (localBase _ root u) (start ≫ (stageAmbientFunctor Z).map u.val.route)

omit [GroupLaw G] [Fintype L] [Finite V] [∀ i,Finite (Z i).W] in
/-- The map used by the fullness and quasiconvexity theorems
is injective for every reached stage. -/
theorem stage_deck_injective (h : OverlapFaithful Z o) (D : Finset (Hyperplane X)) (t : Mask X)
    (root : FreeGroupoid (Stage Z D t))
    (start : AugmentedFoot Z (X := X) (o,0) ⟶ (stageAmbientFunctor Z).obj root) :
    Function.Injective (stageDeckHom Z root start) := by
  intro a b same
  have local_same := (projectedDeckEquiv Z).injective same
  have read : start ≫ (stageAmbientFunctor Z).map a ≫ Groupoid.inv start =
      start ≫ (stageAmbientFunctor Z).map b ≫ Groupoid.inv start := local_same
  apply ambient_stage_faithful Z h D t root start
  exact (cancel_mono (Groupoid.inv start)).mp ((cancel_epi start).mp read)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.uniform_overlap_faithful
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.stage_deck_injective

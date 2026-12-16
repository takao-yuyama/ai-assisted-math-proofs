import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotRealizedCommon
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotFlatGeometryFaithfulness
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotStabilizers

/-! Identify the group of the actual common side with its image
in the cut tree, using the flat inclusion in the ambient stage. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.ChamberGluing WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.CubicalGeometry.Depth
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup
noncomputable section

variable {L V I : Type} {E : L → L → Prop} {X : Local E V} (Z : I → Peripheral X)
variable {D : Finset (Hyperplane X)} {t : Mask X} {a : Hyperplane X} (fresh : a ∉ D)

private abbrev common (a : Hyperplane X) := fun x : Stage Z D t => side Z a 0 x ∧ side Z a 1 x

include fresh in
/-- Transport faithfulness of the realized flat part to the original
common side via the natural comparison in the ambient groupoid. -/
theorem common_faithful_of_flat (root : FreeGroupoid (Stage Z ∅ 0))
    (known : ∀ x : FreeGroupoid (RealizedFlat (D := D) (t := t) (a := a) Z),
      (root ⟶ (fromPart (isFlatCommonFace (D := D) (t := t) (a := a) Z)).obj x) →
        Function.Injective ((fromPart (isFlatCommonFace (D := D) (t := t) (a := a) Z)).mapEnd x))
    (x : FreeGroupoid (CommonSide (D := D) (t := t) Z a))
    (route : root ⟶ (fromPart (common (D := D) (t := t) Z a) ⋙ FreeGroupoid.map (uncut_cell_monotone (D := D) (t := t) Z).functor).obj x) :
    Function.Injective ((fromPart (common (D := D) (t := t) Z a)).mapEnd x) := by
  let eq := realizedCommonEquivalence (t := t) Z fresh
  let F := fromPart (isFlatCommonFace (D := D) (t := t) (a := a) Z)
  let G := fromPart (common (D := D) (t := t) Z a) ⋙ FreeGroupoid.map (uncut_cell_monotone (D := D) (t := t) Z).functor
  let σ : eq.functor ⋙ F ≅ G := commonAmbientComparison (t := t) Z fresh
  have reached : root ⟶ F.obj (eq.functor.obj x) := route ≫ σ.inv.app x
  intro p q same
  have agree : G.map p = G.map q := congrArg (FreeGroupoid.map (uncut_cell_monotone (D := D) (t := t) Z).functor).map same
  apply eq.fullyFaithfulFunctor.map_injective
  have injective := known (eq.functor.obj x) reached
  apply injective
  change (eq.functor ⋙ F).map p = (eq.functor ⋙ F).map q
  apply (cancel_mono (σ.hom.app x)).mp
  rw [σ.hom.naturality p,σ.hom.naturality q,agree]

variable {G : Type} [GroupLaw G] [Fintype L] [Finite V]
variable {o : V} (e : G ≃* loops X o) (P : I → Subgroup G) (p : PeripheralFrame X o Z)
variable [∀ i,Finite (Z i).W]

include fresh in
/-- The geometric double-dot bounds ensure that the actual
common edge space has injective based inclusion. -/
theorem common_side_faithful (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
    (loops_at : ∀ i,p.basedLoops i = (P i).map (inclusion X o e))
    (connected : ∀ i q, ∃ g,Path (Z i).Y (p i) g q)
    (C M : ℕ) (hyp : Rips.FourPoint (metric X o) C)
    (spread : ArtinWall.WallOriginsSeparate X o (2*allowance C 0 M+3*C))
    (chambers : ∀ (k j : CutLocal.live X o (D : Set (Hyperplane X)) t), k ≠ j →
      ∀ x ∈ CutLocal.block X o (D : Set (Hyperplane X)) k.val,
        ∀ y ∈ CutLocal.block X o (D : Set (Hyperplane X)) j.val,
          2*allowance C 0 M+3*C < dist E x.val y.val)
    (overlap : ∀ r s : Coset P, r ≠ s → OverlapBound (metric X o)
      (peripheralSupport X o e P Z p r) (peripheralSupport X o e P Z p s) (4*C) M)
    (x : FreeGroupoid (CommonSide (D := D) (t := t) Z a))
    (route : AugmentedFoot Z (X := X) (o,0) ⟶
      (fromPart (common (D := D) (t := t) Z a) ⋙ FreeGroupoid.map (uncut_cell_monotone (D := D) (t := t) Z).functor).obj x) :
    Function.Injective ((fromPart (common (D := D) (t := t) Z a)).mapEnd x) :=
  common_faithful_of_flat Z fresh _ (fun q r =>
    actual_flat_faithful_of_geometry o a Z e P p sy ir loops_at connected C M hyp spread chambers overlap q r) x route

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.common_side_faithful

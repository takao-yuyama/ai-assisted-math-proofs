import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotActualFlatFaithfulness
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotFlatBlackSimple
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotFlatRedSimple

/-! Under the geometric bounds, every actual double-dot flat edge
space injects on the based groups of the stage. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.FacePotentials WellNestedWordProblem.MalnormalSpecialQuotients.AttachmentForest WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.CubicalGeometry.Depth
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup
noncomputable section

variable {G L V I : Type} [GroupLaw G] [Fintype L] [Finite V]
variable {E : L → L → Prop} {X : Local E V} (o : V)
variable {D : Finset (Hyperplane X)} {t : Mask X} (a : Hyperplane X)
variable (Z : I → Peripheral X) (e : G ≃* loops X o) (P : I → Subgroup G) (p : PeripheralFrame X o Z)
variable [∀ i,Finite (Z i).W]

private abbrev flat := isFlatCommonFace (D := D) (t := t) (a := a) Z
private abbrev foot := AugmentedFoot Z (X := X) (o,0)
private abbrev red := liftedRed Z (flat (D := D) (t := t) a Z) (foot o Z)

theorem actual_monochromatic_simple (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
    (loops_at : ∀ i,p.basedLoops i = (P i).map (inclusion X o e))
    (connected : ∀ i q, ∃ g,Path (Z i).Y (p i) g q) :
    ∀ j,SimplePart (fiber (classify (red (D := D) (t := t) o a Z)) j) := by
  intro j
  rcases j with j|j
  · exact flat_black_fiber_simple Z sy ir j
  · exact flat_red_fiber_simple e P Z p sy ir loops_at connected j

/-- Faithfulness for the actual flat face order with the red and
black simply connected components supplied by its geometry. -/
theorem actual_flat_faithful_of_geometry (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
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
    (x : FreeGroupoid {v // flat (D := D) (t := t) a Z v})
    (route : foot o Z ⟶ (ChamberGluing.fromPart (flat (D := D) (t := t) a Z)).obj x) :
    Function.Injective ((ChamberGluing.fromPart (flat (D := D) (t := t) a Z)).mapEnd x) :=
  actual_flat_faithful o a Z e P p sy ir loops_at connected C M hyp spread chambers overlap
    (actual_monochromatic_simple o a Z e P p sy ir loops_at connected) x route

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.actual_flat_faithful_of_geometry

import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotFlatDartGeometry
import WellNestedWordProblem.MalnormalSpecialQuotients.StageFaithfulness

/-! In the actual flat double-dot edge space the carrier geometry
provides all the incidence hypotheses for faithfulness. The two
monochromatic parts supply the simple-connectivity hypothesis. -/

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
private abbrev redKind := liftedRed Z (flat (D := D) (t := t) a Z) (foot o Z)

/-- For the real flat common part, the monochromatic based groups
are the remaining input to faithfulness of its inclusion. -/
theorem actual_flat_faithful (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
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
    (simple : ∀ j,SimplePart (fiber (classify (redKind (D := D) (t := t) o a Z)) j))
    (x : FreeGroupoid {v // flat (D := D) (t := t) a Z v})
    (route : foot o Z ⟶ (ChamberGluing.fromPart (flat (D := D) (t := t) a Z)).obj x) :
    Function.Injective ((ChamberGluing.fromPart (flat (D := D) (t := t) a Z)).mapEnd x) := by
  let F := Cube.edgeArrangement o a e P Z p C M spread chambers overlap
  let ls := blackFlatLabels (D := D) (t := t) (a := a) (o := o) Z sy ir
  let rs := redFlatLabels (D := D) (t := t) (a := a) (o := o) Z sy ir e P p loops_at connected
  refine stage_faithful Z F (geodesic X o) hyp (flat a Z) (foot o Z) ls rs
    (black_flat_labels_injective Z sy ir)
    (red_flat_labels_injective Z sy ir e P p loops_at connected) simple ?_ ?_ x route
  · intro _ _ d d'
    exact actual_flat_darts_connected Z e P p sy ir loops_at connected d d'
  · intro _ _ d
    let f := mixedOfDart Z e P p sy ir loops_at connected d
    have contact := f.origin_in_contact sy ir
    obtain ⟨⟨u,at_left,read₁⟩,⟨v,at_right,read₂⟩,_⟩ := contact
    have eq : v = u := Subtype.ext (read₂.trans read₁.symm)
    exact ⟨u,at_left,eq ▸ at_right⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.actual_flat_faithful

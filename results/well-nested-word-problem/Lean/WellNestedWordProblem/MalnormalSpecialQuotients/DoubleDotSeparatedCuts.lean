import WellNestedWordProblem.MalnormalSpecialQuotients.UniformSeparatedGeometry
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotUniformFaithfulness
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotActualEdgeFull

/-! The single separated cover supplies the hypotheses for every
actual cut in the filtration. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.CubicalGeometry.Depth
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G L V I : Type} [Fintype L] [Finite V] [Fintype I] [GroupLaw G]
variable {E : L → L → Prop} {X : Local E V} {o : V}
variable (Z : I → Peripheral X) [∀ i, Finite (Z i).W]
variable (e : G ≃* loops X o) (P : I → Subgroup G) (p : PeripheralFrame X o Z)
variable (geo : ArtinWall.SeparatedGeometry X o e P Z p)
variable (sy : ∀ a b,E a b → E b a) (ir : ∀ a, ¬E a a)
variable {D : Finset (Hyperplane X)} {t : Mask X} {a : Hyperplane X}

omit [Fintype I] [∀ i, Finite (Z i).W] in
private theorem short_range :
    2*allowance geo.delta 0 geo.overlapSmall+3*geo.delta ≤
      2*allowance geo.delta 0 geo.overlapSmall+max geo.overlapLarge (3*geo.delta) :=
  Nat.add_le_add_left (le_max_right ..) _

omit [Fintype I] in
include geo sy ir in
theorem separated_overlap_faithful : OverlapFaithful Z o :=
  uniform_overlap_faithful Z e P p sy ir geo.frameLoops geo.peripheralConnected
    geo.delta geo.overlapSmall geo.hyperbolic
    (fun a x y u v edge₁ edge₂ same near =>
      geo.wallSeparation a x y u v edge₁ edge₂ same (near.trans (short_range Z e P p geo)))
    (fun D t k j diff x hx y hy =>
      (short_range Z e P p geo).trans_lt (geo.chamberSeparation D t k j diff x hx y hy)) geo.overlap₄

include geo sy ir in
theorem separated_cut_edge_full
    (root : FreeGroupoid (Stage Z D t))
    (route : AugmentedFoot Z (X := X) (o,0) ⟶ (stageAmbientFunctor Z).obj root)
    (fresh : a ∉ D) (u v : CutNode root (side Z a 0) (side Z a 1))
    (edge : (Cut root (side Z a 0) (side Z a 1)).Adj u v) :
    letI := Cube.redLabelAction o e P
    TreeFilling.Full (MulAction.stabilizer (End (Cube.Foot (X := X) (o,0))) : Coset P → Subgroup _)
      ((cutStabilizer root (side Z a 0) (side Z a 1) u ⊓ cutStabilizer root (side Z a 0) (side Z a 1) v).map
        (stageDeckHom Z root route)) :=
  actual_cut_edge_full Z sy ir e P p geo.frameLoops geo.peripheralConnected root route fresh
    geo.delta geo.overlapSmall geo.overlapLarge geo.hyperbolic geo.enough geo.wallSeparation
    (geo.chamberSeparation D t) geo.overlap₄ geo.overlap₈ geo.superconvex geo.cosetsSeparated u v edge

variable {T : Type} {ev : T → G}

include geo sy ir in
theorem separated_stage_quasiconvex (m : Marking ev) (K : ℕ)
    (word_hyp : Rips.FourPoint (wordDistance m) K)
    (root : FreeGroupoid (Stage Z D t))
    (route : AugmentedFoot Z (X := X) (o,0) ⟶ (stageAmbientFunctor Z).obj root) :
    ∃ Q, IsQuasiconvex m
      ((stageDeckHom Z root route).range.map (originalDeckHom X o e)) Q :=
  actual_stage_quasiconvex Z e P p geo.delta geo.overlapSmall
    (fun k j diff x hx y hy =>
      (short_range Z e P p geo).trans_lt (geo.chamberSeparation D t k j diff x hx y hy))
    geo.overlap₄ sy ir geo.frameLoops geo.peripheralConnected geo.hyperbolic m K word_hyp root route

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.separated_overlap_faithful
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.separated_cut_edge_full
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.separated_stage_quasiconvex

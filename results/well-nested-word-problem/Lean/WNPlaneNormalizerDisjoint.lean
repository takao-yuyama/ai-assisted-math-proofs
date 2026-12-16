import WNPlaneNormalizerLifts
import WNNormalizerFourWords

/-! Return the actual ambient subgroup requested by the four-block
grammar transfer, and reduce global finite action to polynomial growth
only for disjoint pairs. -/
namespace WNPlane.FreeLift
open WellNestedWordProblem.NormalizerReduction VirtualCentralizer
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.GrammarDifferences (read)
open WellNestedMCFG
attribute [local instance] WNPlane.projectInstance
variable {G T:Type} [Group G] {H K:Subgroup G} {norm:H≤Subgroup.normalizer (K:Set G)}

def Lifts.sub (L:Lifts H K norm) : Subgroup G := (H.subtype.comp L.morphism).range

theorem Lifts.below (L:Lifts H K norm) : L.sub≤H := by
  rintro _ ⟨w,rfl⟩; exact (L.morphism w).property

theorem Lifts.fg (L:Lifts H K norm) : L.sub.FG :=
  (Group.fg_iff_subgroup_fg L.sub).mp (inferInstanceAs (Group.FG (H.subtype.comp L.morphism).range))

theorem Lifts.apart (L:Lifts H K norm) : Disjoint L.sub K := by
  apply disjoint_iff_inf_le.mpr
  intro y hy
  obtain ⟨⟨w,rfl⟩,hk⟩ := hy
  obtain rfl := L.disjoint w hk
  exact (H.subtype.comp L.morphism).map_one

theorem Lifts.same_image (L:Lifts H K norm) :
    (action L.sub K (L.below.trans norm)).range=(action H K norm).range := by
  ext t
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨⟨g.val,L.below g.property⟩,rfl⟩
  · intro member
    rw [←L.image] at member
    obtain ⟨w,rfl⟩ := member
    exact ⟨⟨(L.morphism w:G),w,rfl⟩,rfl⟩

theorem Lifts.four_blocks (L:Lifts H K norm) (u v:L.sub) (t:K) :
    (u:G)*(t:G)*(v:G)*(t:G)⁻¹=1 ↔ u*v=1 ∧ action L.sub K (L.below.trans norm) u t=t :=
  WellNestedWordProblem.NormalizerReduction.four_blocks _ _ _ L.apart _ _ _

def DisjointGrowth (G:Type) [Group G] := ∀F K:Subgroup G,F.FG→∀n:F≤Subgroup.normalizer (K:Set G),
  Disjoint F K→(∀J:Subgroup G,J≤K→J.FG→Finite J)→
    PolynomialGrowth.HasPolynomialGrowth (F⧸WellNestedWordProblem.FixedAction.almost (action F K n))

theorem finite_action_of_disjoint_growth (tf:TorsionFiniteWP) {ev:T→G} (m:Marking ev) (wp:IsWellNestedMCFL {w | read ev w=1})
    (growth:DisjointGrowth G) : FiniteAction G := by
  intro H K fg norm loc
  rcases normalizer_lifts tf m wp H K fg norm loc with finite|lifted
  · exact finite
  · obtain ⟨L⟩ := lifted
    rw [←L.same_image]
    exact finite_action_of_growth m wp L.sub K L.fg (L.below.trans norm) loc (growth _ _ L.fg _ L.apart loc)

#print axioms finite_action_of_disjoint_growth
end WNPlane.FreeLift

import WNGeometryCyclicEndpoints
import WellNestedWordProblem.AnnulusSplitting.TransportedPoles
import WNMinimalRankSubgroup

/-! The two-point sets in the ordinary boundary provide the cyclic directions
for accessibility. The action, uniqueness of the direction of a nonidentity
element, and cyclic stabilizers restrict to any subgroup of the original
group. -/

namespace WellNestedWordProblem.FiniteCyclicHierarchy

structure CyclicDirections (G : Type) [Group G] where
  Points : Type
  action : MulAction G Points
  unique : let _ := action; ∀ g : G, g ≠ 1 → ∃! p : Points, g • p = p
  cyclic : let _ := action; ∀ p : Points, IsCyclic (MulAction.stabilizer G p)

namespace CyclicDirections

variable {G H : Type} [Group G] [Group H]

def restrict (D : CyclicDirections G) (f : H →* G) (injective : Function.Injective f) :
    CyclicDirections H where
  Points := D.Points
  action := let _ := D.action; MulAction.compHom D.Points f
  unique := by
    dsimp only
    intro g ne
    have moved : f g ≠ 1 := fun eq => ne (injective (eq.trans f.map_one.symm))
    exact D.unique (f g) moved
  cyclic := by
    dsimp only
    intro p
    let _ := D.action
    let _ := MulAction.compHom D.Points f
    let _ := D.cyclic p
    let hom : MulAction.stabilizer H p →* MulAction.stabilizer G p :=
      { toFun := fun g => ⟨f g.val, g.property⟩
        map_one' := Subtype.ext f.map_one
        map_mul' := fun g h => Subtype.ext (f.map_mul g.val h.val) }
    exact isCyclic_of_injective hom (fun _ _ eq => Subtype.ext (injective (congrArg Subtype.val eq)))

/-- Commuting with a nonidentity element preserves its unique direction. -/
theorem fixes_of_commute (D : CyclicDirections G) :
    let _ := D.action
    ∀ {a b : G} (_ne : b ≠ 1) {p : D.Points}, b • p = p → Commute a b → a • p = p := by
  dsimp only
  intro a b ne p fixed commute
  let _ := D.action
  have h : b • (a • p) = a • p := by
    rw [← mul_smul, ← commute.eq, mul_smul, fixed]
  exact (D.unique b ne).unique h fixed

end CyclicDirections

section Boundary

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.RayBoundary Set
open MullerSchupp.CenterGeometry (Marking)
open MullerSchupp.GroupComparisons (GroupLaw)
attribute [local instance] Electric.Combing.toGroup

variable {G T : Type} [GroupLaw G] {ev : T → G}
variable (m : Marking ev) (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
variable (tf : ∀ g : G, IsOfFinOrder g → g = 1)

local notation "X" => Boundary (wordDistance m) (1 : G)
local notation "α" => boundaryAction m C hyp

/-- The subtype excludes the diagonal, so invariance by a nonidentity
element identifies its entire pole pair. -/
private def Pairs (B : Type) := {P : Set B // ∃ x y, x ≠ y ∧ P = {x, y}}

@[instance_reducible] private noncomputable def pairAction {B : Type} [TopologicalSpace B]
    (act : G →* B ≃ₜ B) : MulAction G (Pairs B) where
  smul g P := ⟨act g '' P.val, by
    obtain ⟨x, y, different, eq⟩ := P.property
    exact ⟨act g x, act g y, (act g).injective.ne different, by simp [eq]⟩⟩
  one_smul P := by
    apply Subtype.ext
    change act 1 '' P.val = P.val
    rw [map_one]
    exact image_id _
  mul_smul g h P := by
    apply Subtype.ext
    change act (g * h) '' P.val = act g '' (act h '' P.val)
    rw [map_mul]
    change (fun x => act g (act h x)) '' P.val = _
    exact (image_image _ _ _).symm

include tf in
/-- A nonidentity element fixes precisely one pair. Its stabilizer is
virtually cyclic by the existing pole theorem and hence cyclic. -/
private theorem exists_unique_pair (g : G) (ne : g ≠ 1) :
    let _ := pairAction α
    ∃! P : Pairs X, g • P = P := by
  dsimp only
  let _ := pairAction α
  have injective : Function.Injective (fun n : ℤ => g ^ n) :=
    injective_zpow_iff_not_isOfFinOrder.mpr (fun finite => ne (tf g finite))
  obtain ⟨p, q, distinct, along, against⟩ :=
    signed_power_endpoints m C hyp injective
  obtain ⟨fix, _⟩ := pole_stabilizer_index m C hyp injective distinct along against
  refine ⟨⟨{p, q}, p, q, distinct, rfl⟩, Subtype.ext fix, fun S eq => ?_⟩
  obtain ⟨x, y, different, atS⟩ := S.property
  have keep : α g '' ({x, y} : Set X) = {x, y} := by
    have h := congrArg Subtype.val eq
    change α g '' S.val = S.val at h
    rwa [atS] at h
  apply Subtype.ext
  refine atS.trans (invariant_pair_eq_poles m C hyp injective along against different ?_)
  exact fun z hz => keep ▸ mem_image_of_mem (α g) hz

include tf in
private theorem pair_stabilizer_cyclic (P : Pairs X) :
    let _ := pairAction α
    IsCyclic (MulAction.stabilizer G P) := by
  dsimp only
  let _ := pairAction α
  let H := MulAction.stabilizer G P
  by_cases small : ∀ g : H, g = 1
  · apply isCyclic_iff_exists_zpowers_eq_top.mpr
    exact ⟨1, by ext g; simp [small g]⟩
  obtain ⟨g, nonidentity⟩ := not_forall.mp small
  have gn : (g : G) ≠ 1 := fun eq => nonidentity (Subtype.ext eq)
  have injective : Function.Injective (fun n : ℤ => (g : G) ^ n) :=
    injective_zpow_iff_not_isOfFinOrder.mpr (fun finite => gn (tf g finite))
  obtain ⟨p, q, distinct, along, against⟩ :=
    signed_power_endpoints m C hyp injective
  obtain ⟨x, y, different, atP⟩ := P.property
  have fixed : α (g : G) '' ({x, y} : Set X) = {x, y} := by
    have same := congrArg Subtype.val (show (g : G) • P = P from g.property)
    change α (g : G) '' P.val = P.val at same
    rwa [atP] at same
  have same : P.val = {p, q} := atP.trans
    (invariant_pair_eq_poles m C hyp injective along against different
      (fun z hz => fixed ▸ mem_image_of_mem (α (g : G)) hz))
  have stab : MulAction.stabilizer G P = boundaryStab α P.val := by
    ext a
    change a • P = P ↔ α a '' P.val = P.val
    exact ⟨congrArg Subtype.val, fun eq => Subtype.ext eq⟩
  rw [stab, same]
  obtain ⟨contains, index⟩ := pole_stabilizer_index m C hyp injective distinct along against
  let K := boundaryStab α ({p, q} : Set X)
  let z : K := ⟨g, contains⟩
  let _ : Group.IsVirtuallyCyclic K := ⟨⟨Subgroup.zpowers z, inferInstance, index⟩⟩
  exact CyclicStabilizers.torsionfree_cyclic
    (WellNestedWordProblem.Classification.torsionfree_preimage tf K.subtype K.subtype_injective)

private noncomputable def directionsOfFourPointMetric : CyclicDirections G where
  Points := Pairs X
  action := pairAction α
  unique := exists_unique_pair m C hyp tf
  cyclic := pair_stabilizer_cyclic m C hyp tf

end Boundary

attribute [local instance] WNPlane.projectInstance in
noncomputable def directionsOfFourPoint {G T : Type} [Group G] {ev : T → G}
    (m : MullerSchupp.CenterGeometry.Marking ev) (C : ℕ) (hyp : WellNestedWordProblem.Geometry.Rips.FourPoint (WellNestedWordProblem.Geometry.wordDistance m) C)
    (tf : ∀ g : G, IsOfFinOrder g → g = 1) : CyclicDirections G := by
  let original : Group G := inferInstance
  have agrees : WellNestedWordProblem.Geometry.Electric.Combing.toGroup G = original := Group.ext rfl
  have transferred : let _ := WellNestedWordProblem.Geometry.Electric.Combing.toGroup G; ∀ g : G, IsOfFinOrder g → g = 1 :=
    (congrArg (fun inst : Group G => let _ := inst; ∀ g : G, IsOfFinOrder g → g = 1) agrees).mpr tf
  exact (congrArg (fun inst : Group G => @CyclicDirections G inst) agrees).mp
    (directionsOfFourPointMetric m C hyp transferred)

end WellNestedWordProblem.FiniteCyclicHierarchy

#print axioms WellNestedWordProblem.FiniteCyclicHierarchy.directionsOfFourPoint

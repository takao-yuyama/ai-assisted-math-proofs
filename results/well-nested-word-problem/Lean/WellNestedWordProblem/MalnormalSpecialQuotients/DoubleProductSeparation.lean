import WNGeometryDeepJoin
import WellNestedWordProblem.MalnormalSpecialQuotients.DeepProductRefinement
import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteCosetProducts

/-! Minasyan's double-coset separability argument from quasiconvex
subgroup separability, using the existing word-distance geometry. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup
variable {G T : Type} [GroupLaw G] {ev : T → G}

def QuasiconvexSubgroupSeparability (m : Marking ev) : Prop :=
  ∀ (H : Subgroup G) (Q : ℕ), IsQuasiconvex m H Q → Separates H

theorem deep_refinement_with_quasiconvex_join (m : Marking ev) (C K R : ℕ)
    (hyp : Rips.FourPoint (wordDistance m) C) (A B : Subgroup G)
    {P Q : ℕ} (qA : IsQuasiconvex m A P) (qB : IsQuasiconvex m B Q)
    (turns : ∀ i, JunctionBound m (alternatingGroup A B i) (alternatingGroup A B (i+1)) K)
    (sep : Separates (A⊓B)) (N : FiniteIndexNormalSubgroup G) :
    ∃ U : Subgroup G, U.FiniteIndex ∧ A⊓B≤U ∧ U≤saturation (A⊓B) N ∧
      DeepOutsideIntersection m A B (A⊓U) (B⊓U) R ∧
      ∃ W, IsQuasiconvex m ((A⊓U)⊔(B⊓U)) W := by
  obtain ⟨U,idx,contains,within,exclude⟩ :=
    deep_refinements_containing_intersection m A B sep (max R (K+2*C)) N
  let _ : U.FiniteIndex := idx
  let _ := intersection_refinement_finiteIndex A U
  let _ := intersection_refinement_finiteIndex B U
  let A' := A⊓U
  let B' := B⊓U
  have a : A'≤A := inf_le_left
  have b : B'≤B := inf_le_left
  have aI : A⊓B≤A' := le_inf inf_le_left contains
  have bI : A⊓B≤B' := le_inf inf_le_right contains
  have depth : DeepOutsideIntersection m A B A' B' (max R (K+2*C)) := by
    intro x member miss
    by_contra! short
    have near : x∈U := by
      rcases member with ha|hb
      · exact ha.2
      · exact hb.2
    exact miss (exclude x near short)
  obtain ⟨P',qA'⟩ := finite_index_in_ambient_is_quasiconvex m A a qA
  obtain ⟨Q',qB'⟩ := finite_index_in_ambient_is_quasiconvex m B b qB
  have deepJoin : DeepOutsideIntersection m A B A' B' (K+2*C) :=
    fun x hx outside => (Nat.le_max_right ..).trans_lt (depth x hx outside)
  have qc := quasiconvex_join_of_deep_refinements m C K hyp A B A' B' a b aI bI turns qA' qB' deepJoin
  exact ⟨U,idx,contains,within,fun x hx miss => (Nat.le_max_left ..).trans_lt (depth x hx miss),qc⟩

/-- The product of two quasiconvex subgroups of a hyperbolic
group with quasiconvex subgroup separability is separable. -/
theorem double_product_separable (m : Marking ev) (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
    (qsep : QuasiconvexSubgroupSeparability m) (A B : Subgroup G)
    {P Q : ℕ} (qA : IsQuasiconvex m A P) (qB : IsQuasiconvex m B Q) :
    SubsetSeparable ((A : Set G)*(B : Set G)) := by
  intro g outside
  obtain ⟨K,turns⟩ := alternating_junction_bound m C hyp A B qA qB
  let R := (wordDistance m).d 1 g
  have sep := separates_subgroup_intersection (qsep A P qA) (qsep B Q qB)
  let trivial := FiniteIndexNormalSubgroup.ofSubgroup (⊤ : Subgroup G)
  obtain ⟨U,idx,contains,_,deep,W,qS⟩ :=
    deep_refinement_with_quasiconvex_join m C K (R+3*K+5*C) hyp A B qA qB turns sep trivial
  let _ : U.FiniteIndex := idx
  let _ := intersection_refinement_finiteIndex A U
  let _ := intersection_refinement_finiteIndex B U
  let A' := A⊓U
  let B' := B⊓U
  let S : Subgroup G := A'⊔B'
  have no : ∀ a∈A, ∀ b∈B, ∀ z∈S, a*z*b≠g := by
    intro a ha b hb z hz eq
    obtain ⟨x,hx,y,hy,prod⟩ := no_short_new_between_products m C K R hyp A B A' B'
      inf_le_left inf_le_left (le_inf inf_le_left contains) (le_inf inf_le_right contains)
      turns deep g le_rfl ⟨a,ha,b,hb,⟨z,hz⟩,eq⟩
    exact outside (Set.mem_mul.mpr ⟨x,hx,y,hy,prod⟩)
  exact separate_using_intermediate_subgroup A B A' B' S le_sup_left le_sup_right (qsep S W qS) g no

end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.deep_refinement_with_quasiconvex_join
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.double_product_separable

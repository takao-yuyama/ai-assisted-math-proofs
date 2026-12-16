import WellNestedWordProblem.MalnormalSpecialQuotients.TripleProductSeparation
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleCosetFibers

/-! Preserve disjointness of two finite unions of wall-contact
double cosets fibrewise over a preliminary finite cover. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex
open scoped Pointwise

theorem common_normal_refinement {G J : Type} [Group G] [Finite J]
    (given : FiniteIndexNormalSubgroup G) (K : J → FiniteIndexNormalSubgroup G) :
    ∃ N : FiniteIndexNormalSubgroup G, N.toSubgroup≤given.toSubgroup ∧
      ∀ j, N.toSubgroup≤(K j).toSubgroup := by
  let A : Subgroup G := ⨅ j, (K j).toSubgroup
  let _ : A.FiniteIndex := Subgroup.finiteIndex_iInf (fun j => inferInstanceAs (K j).toSubgroup.FiniteIndex)
  let _ : A.Normal := ⟨fun x hx y => Subgroup.mem_iInf.mpr fun j =>
    (K j).isNormal'.conj_mem x (Subgroup.mem_iInf.mp hx j) y⟩
  let N := given ⊓ FiniteIndexNormalSubgroup.ofSubgroup A
  exact ⟨N,fun _ h => h.1,fun j _ h => Subgroup.mem_iInf.mp h.2 j⟩

section
variable {G I J : Type} [Group G] [Finite I] [Finite J]

/-- Finitely many double-coset intersections are excluded in one
finite quotient, independently in each specified coarse fibre. -/
theorem finite_cover_preserves_disjoint_double_coset_fibers
    (N₀ : FiniteIndexNormalSubgroup G) (A B P : Subgroup G)
    (u : I → G) (v : J → G) (bad : Set (G⧸N₀.toSubgroup))
    (disj : ∀ c∈bad, Disjoint
      ((⋃ i, doubleCosetSet A P (u i)) ∩ {x | (QuotientGroup.mk' N₀.toSubgroup) x=c})
      ((⋃ j, doubleCosetSet B P (v j)) ∩ {x | (QuotientGroup.mk' N₀.toSubgroup) x=c}))
    (sep : ∀ r s : G, SubsetSeparable
      (((A⊓N₀.toSubgroup).map (MulAut.conj r⁻¹).toMonoidHom : Set G)*
        (((P⊓N₀.toSubgroup) : Set G)*((B⊓N₀.toSubgroup).map (MulAut.conj s⁻¹).toMonoidHom : Set G)))) :
    ∃ N : FiniteIndexNormalSubgroup G, N.toSubgroup≤N₀.toSubgroup ∧
      ∀ c∈bad, ImagesDisjoint N
        ((⋃ i, doubleCosetSet A P (u i)) ∩ {x | (QuotientGroup.mk' N₀.toSubgroup) x=c})
        ((⋃ j, doubleCosetSet B P (v j)) ∩ {x | (QuotientGroup.mk' N₀.toSubgroup) x=c}) := by
  classical
  let A' := A⊓N₀.toSubgroup
  let B' := B⊓N₀.toSubgroup
  let P' := P⊓N₀.toSubgroup
  let Left (c : G⧸N₀.toSubgroup) := Σ i : I, quotientDoubleFiber A P N₀ (u i) c
  let Right (c : G⧸N₀.toSubgroup) := Σ j : J, quotientDoubleFiber B P N₀ (v j) c
  let Test := Σ c : bad, Left c.val × Right c.val
  let lc (c) (i : Left c) := doubleFiberCenter A P N₀ (u i.1) c i.2
  let rc (c) (j : Right c) := doubleFiberCenter B P N₀ (v j.1) c j.2
  have subsetL (c) (i : Left c) :
      doubleCosetSet A' P' (lc c i) ⊆
      ((⋃ i, doubleCosetSet A P (u i)) ∩ {x | (QuotientGroup.mk' N₀.toSubgroup) x=c}) := by
    intro x hx
    have inFibre : x∈doubleCosetSet A P (u i.1) ∩ {x | (QuotientGroup.mk' N₀.toSubgroup) x=c} := by
      rw [double_coset_fiber_eq]
      exact Set.mem_iUnion.mpr ⟨i.2,hx⟩
    exact ⟨Set.mem_iUnion.mpr ⟨i.1,inFibre.1⟩,inFibre.2⟩
  have subsetR (c) (j : Right c) :
      doubleCosetSet B' P' (rc c j) ⊆
      ((⋃ j, doubleCosetSet B P (v j)) ∩ {x | (QuotientGroup.mk' N₀.toSubgroup) x=c}) := by
    intro x hx
    have inFibre : x∈doubleCosetSet B P (v j.1) ∩ {x | (QuotientGroup.mk' N₀.toSubgroup) x=c} := by
      rw [double_coset_fiber_eq]
      exact Set.mem_iUnion.mpr ⟨j.2,hx⟩
    exact ⟨Set.mem_iUnion.mpr ⟨j.1,inFibre.1⟩,inFibre.2⟩
  have local_ (j : Test) : ∃ N : FiniteIndexNormalSubgroup G, ImagesDisjoint N
      (doubleCosetSet A' P' (lc j.1.val j.2.1)) (doubleCosetSet B' P' (rc j.1.val j.2.2)) := by
    exact finite_separation_of_disjoint_double_cosets A' B' P' _ _
      ((disj j.1.val j.1.property).mono (subsetL _ _) (subsetR _ _)) (sep _ _)
  choose K good using local_
  let _ : Finite Test := inferInstanceAs (Finite (Σ c : bad,
    (Σ i : I, quotientDoubleFiber A P N₀ (u i) c.val) × (Σ j : J, quotientDoubleFiber B P N₀ (v j) c.val)))
  obtain ⟨N,inc,refines⟩ := common_normal_refinement N₀ K
  refine ⟨N,inc,?_⟩
  intro c hc x hx y hy
  obtain ⟨i,inI⟩ := Set.mem_iUnion.mp hx.1
  obtain ⟨j,inJ⟩ := Set.mem_iUnion.mp hy.1
  have first : x∈⋃ a : quotientDoubleFiber A P N₀ (u i) c,
      doubleCosetSet A' P' (doubleFiberCenter A P N₀ (u i) c a) := by
    rw [←double_coset_fiber_eq]
    exact ⟨inI,hx.2⟩
  have second : y∈⋃ b : quotientDoubleFiber B P N₀ (v j) c,
      doubleCosetSet B' P' (doubleFiberCenter B P N₀ (v j) c b) := by
    rw [←double_coset_fiber_eq]
    exact ⟨inJ,hy.2⟩
  obtain ⟨partI,hI⟩ := Set.mem_iUnion.mp first
  obtain ⟨partJ,hJ⟩ := Set.mem_iUnion.mp second
  let index : Test := ⟨⟨c,hc⟩,⟨i,partI⟩,⟨j,partJ⟩⟩
  exact ((good index).refine (refines index)) _ hI _ hJ

end

section
attribute [local instance] Electric.Combing.toGroup
variable {G T I J : Type} [GroupLaw G] [Finite I] [Finite J] {ev : T → G}

/-- In a finite special model, the disjointness in specified coarse
fibres is preserved in a further finite normal cover. -/
theorem special_cover_preserves_disjoint_double_coset_fibers
    (m : Marking ev) (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
    (model : FiniteSpecialModel G) (N₀ : FiniteIndexNormalSubgroup G) (A B P : Subgroup G) {Q R S : ℕ}
    (qcA : IsQuasiconvex m A Q) (qcB : IsQuasiconvex m B R) (qcP : IsQuasiconvex m P S)
    (u : I → G) (v : J → G) (bad : Set (G⧸N₀.toSubgroup))
    (disj : ∀ c∈bad, Disjoint
      ((⋃ i, doubleCosetSet A P (u i)) ∩ {x | (QuotientGroup.mk' N₀.toSubgroup) x=c})
      ((⋃ j, doubleCosetSet B P (v j)) ∩ {x | (QuotientGroup.mk' N₀.toSubgroup) x=c})) :
    ∃ N : FiniteIndexNormalSubgroup G, N.toSubgroup≤N₀.toSubgroup ∧
      ∀ c∈bad, ImagesDisjoint N
        ((⋃ i, doubleCosetSet A P (u i)) ∩ {x | (QuotientGroup.mk' N₀.toSubgroup) x=c})
        ((⋃ j, doubleCosetSet B P (v j)) ∩ {x | (QuotientGroup.mk' N₀.toSubgroup) x=c}) := by
  apply finite_cover_preserves_disjoint_double_coset_fibers N₀ A B P u v bad disj
  let _ := intersection_refinement_finiteIndex A N₀.toSubgroup
  let _ := intersection_refinement_finiteIndex B N₀.toSubgroup
  let _ := intersection_refinement_finiteIndex P N₀.toSubgroup
  obtain ⟨q,qA⟩ := finite_index_in_ambient_is_quasiconvex m A (inf_le_left (b := N₀.toSubgroup)) qcA
  obtain ⟨r,qB⟩ := finite_index_in_ambient_is_quasiconvex m B (inf_le_left (b := N₀.toSubgroup)) qcB
  obtain ⟨s,qP⟩ := finite_index_in_ambient_is_quasiconvex m P (inf_le_left (b := N₀.toSubgroup)) qcP
  intro x y
  exact triple_product_separable_in_special_group m C hyp model _ _ _
    (conjugate_subgroup m C hyp _ qA x⁻¹) qP (conjugate_subgroup m C hyp _ qB y⁻¹)

end
end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.finite_cover_preserves_disjoint_double_coset_fibers
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.special_cover_preserves_disjoint_double_coset_fibers

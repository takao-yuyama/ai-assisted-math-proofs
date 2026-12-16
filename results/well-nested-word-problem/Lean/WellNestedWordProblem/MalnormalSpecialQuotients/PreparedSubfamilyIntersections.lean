import WellNestedWordProblem.MalnormalSpecialQuotients.PreparedCarrierFamily
import WellNestedWordProblem.MalnormalSpecialQuotients.ConvexBankQuasiconvex

/-! Prepare all nonempty based intersections of a finite
convex family at once, preserving its common retained group. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge
open scoped Pointwise
noncomputable section

variable {G W I : Type} [Group G] [MulAction G W] {D : Distance W}

def ConvexCarrierProductSeparable (D : Distance W) : Prop :=
  ∀ (A B : Set W) (P Q : Subgroup G), A.Nonempty → B.Nonempty →
    Convex D A → Convex D B → HasOrbitBank P A → HasOrbitBank Q B →
    SubsetSeparable ((P : Set G)*(Q : Set G))

def carrierIntersection (B : I→Set W) (J : Set I) : Set W :=
  ⋂ j : J, B j.val

structure PreparedSubfamilies (D : Distance W) (B : I→Set W) (N : Subgroup G)
    (R S : ℕ) : Prop where
  short : ∀ (J : Set I), J.Nonempty → ∀ g∈N, ∀ x∈carrierIntersection B J, ∀ y∈carrierIntersection B J,
    D.d x (g • y)≤R → g • carrierIntersection B J=carrierIntersection B J
  contact : ∀ (J K : Set I), J.Nonempty → K.Nonempty → ∀ g∈N,
    (Superconvex.neighborhood D (carrierIntersection B J) S∩g • carrierIntersection B K).Nonempty →
    (carrierIntersection B J∩g • carrierIntersection B K).Nonempty

theorem prepare_based_subfamily_intersections [Finite I]
    (iso : ∀ (g : G) (x y : W), D.d (g • x) (g • y)=D.d x y)
    (proper : ∀ (x : W) (R : ℕ), {y | D.d y x≤R}.Finite)
    (free : ∀ (x : W) (g h : G), g • x=h • x → g=h)
    (B : I→Set W) (b : W) (bB : ∀ i, b∈B i) (cv : ∀ i, Convex D (B i))
    (banks : ∀ i, HasOrbitBank (MulAction.stabilizer G (B i)) (B i))
    (sep : ConvexCarrierProductSeparable (G := G) D)
    (R S : ℕ) (retained given : Subgroup G) [given.FiniteIndex]
    (inside : retained≤given) (keep : ∀ i, retained≤MulAction.stabilizer G (B i)) :
    ∃ N : Subgroup G, N.FiniteIndex ∧ retained≤N ∧ N≤given ∧ PreparedSubfamilies D B N R S := by
  let J := {s : Set I // s.Nonempty}
  let F (j : J) := carrierIntersection B j.val
  let P (j : J) := MulAction.stabilizer G (F j)⊓given
  have occupied (j : J) : b∈F j := Set.mem_iInter.mpr (fun i => bB i.val)
  have cF (j : J) : Convex D (F j) := by
    intro x hx y hy m bt
    exact Set.mem_iInter.mpr (fun i => cv i.val x (Set.mem_iInter.mp hx i) y (Set.mem_iInter.mp hy i) m bt)
  have orbit (j : J) : HasOrbitBank (P j) (F j) := by
    let _ : Nonempty ↥j.val := j.property.to_subtype
    exact restrict_orbit_bank_group _ given _ (finite_family_intersection_has_carrier_bank
      free (fun i : j.val => B i.val) (fun i => banks i.val))
  have keepAll (j : J) : retained≤P j := by
    refine le_inf ?_ inside
    intro g hg
    have each (i : j.val) : g • B i.val=B i.val := keep i.val hg
    apply Set.Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact Set.mem_iInter.mpr (fun i => each i ▸ Set.smul_mem_smul_set (Set.mem_iInter.mp hx i))
    · intro x hx
      have inv (i : j.val) : g⁻¹ • B i.val=B i.val := keep i.val (retained.inv_mem hg)
      exact ⟨g⁻¹ • x,Set.mem_iInter.mpr (fun i => inv i ▸ Set.smul_mem_smul_set
        (Set.mem_iInter.mp hx i)),smul_inv_smul _ _⟩
  obtain ⟨N,idx,retain,below,safe,contacts⟩ := prepare_finite_based_carrier_family iso proper free F P orbit
    b occupied (fun j k => sep (F j) (F k) (P j) (P k) ⟨b,occupied j⟩ ⟨b,occupied k⟩
      (cF j) (cF k) (orbit j) (orbit k)) R S retained given inside keepAll
  refine ⟨N,idx,retain,below,⟨?_,?_⟩⟩
  · intro j live g hg x hx y hy distance
    exact (safe ⟨j,live⟩ g hg x hx y hy distance).1
  · intro j k liveJ liveK g hg meeting
    exact contacts ⟨j,liveJ⟩ ⟨k,liveK⟩ g hg meeting

end

namespace ArtinWall

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G L V T : Type} [GroupLaw G] [Fintype L] [Finite V] {E : L→L→Prop}
variable (X : Local E V) (o : V) (e : G≃*loops X o) {ev : T→G}

theorem convex_carrier_products_separable_in_special_model
    (m : Marking ev) (C K : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
    (localHyp : Rips.FourPoint (metric X o) K)
    (symm : ∀ a b, E a b → E b a) (ir : ∀ a, ¬E a a) :
    letI := markedDeckAction X o e
    ConvexCarrierProductSeparable (G := G) (metric X o) := by
  let _ := markedDeckAction X o e
  intro A B P Q liveA liveB cvA cvB bankA bankB
  let model : FiniteSpecialModel G := ⟨L,V,inferInstance,inferInstance,E,symm,ir,X,o,⟨e⟩⟩
  obtain ⟨I,fI,u,readA⟩ := bankA
  obtain ⟨J,fJ,v,readB⟩ := bankB
  let _ : Finite I := fI
  let _ : Finite J := fJ
  obtain ⟨R,qcA⟩ := quasiconvex_of_finite_convex_orbit_bank X o e m C K hyp localHyp P u
    (readA.symm ▸ liveA) (readA.symm ▸ cvA)
  obtain ⟨S,qcB⟩ := quasiconvex_of_finite_convex_orbit_bank X o e m C K hyp localHyp Q v
    (readB.symm ▸ liveB) (readB.symm ▸ cvB)
  exact double_product_separable m C hyp
    (fun H V qc => (quasiconvex_special_subgroup m model C V hyp H qc).2) P Q qcA qcB

end
end ArtinWall
end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.prepare_based_subfamily_intersections
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.convex_carrier_products_separable_in_special_model

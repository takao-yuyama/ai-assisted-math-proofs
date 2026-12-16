import WellNestedWordProblem.MalnormalSpecialQuotients.CarrierAmalgamCompactness
import WellNestedWordProblem.MalnormalSpecialQuotients.DevelopedOrbitHullModel

/-! In a compact special development the carrier amalgam from the
finite cover has an actual finite local model. Its development is
the uniformly bounded convex hull of the carrier tree. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.CarrierAmalgam
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G L V T : Type} [GroupLaw G] [Fintype L] [Finite V]
variable {E : L→L→Prop} (X : Local E V) (o : V) (e : G≃*loops X o) {ev : T→G}

theorem finite_based_model_for_carrier_amalgam
    (m : Marking ev) (B C : ℕ) (hyp : Rips.FourPoint (wordDistance m) B)
    (localHyp : Rips.FourPoint (metric X o) C)
    (symm : ∀ a b, E a b → E b a) (ir : ∀ a, ¬E a a)
    (A A' : Set (sites X o)) (cvA : GateBridge.Convex (metric X o) A)
    (cvA' : GateBridge.Convex (metric X o) A') (base : baseSite X o∈A∩A')
    (a a' : sites X o) (R R' Q Q' : ℕ)
    (given : FiniteIndexNormalSubgroup G) :
    letI := markedDeckAction X o e
    (∀ x∈A, ∃ h ∈ MulAction.stabilizer G A, (metric X o).d x (h • a)≤R) →
    (∀ x∈A', ∃ h ∈ MulAction.stabilizer G A', (metric X o).d x (h • a')≤R') →
    IsQuasiconvex m (MulAction.stabilizer G A) Q →
    IsQuasiconvex m (MulAction.stabilizer G A') Q' →
    ∃ N : FiniteIndexNormalSubgroup G, N.toSubgroup≤given.toSubgroup ∧
      let H := carrierJoin A A' N.toSubgroup
      letI := MulAction.compHom (sites X o) H.subtype
      let S := ⋃ t : Node (G := H) A A', carrier A A' t
      (incidence (G := H) A A').IsTree ∧
      ∃ P : Peripheral X, Finite P.W ∧ ∃ p : P.W, P.vertex p=o ∧
        loops P.Y p=H.map (inclusion X o e) ∧
        sites P.Y p=Subtype.val '' developedHull X o S ∧
        (∀ v∈developedHull X o S, ∃ w∈S, (metric X o).d v w≤Fintype.card L*(11*C)) := by
  let _ := markedDeckAction X o e
  intro nearA nearB qcA qcB
  let D := metric X o
  let model : FiniteSpecialModel G := ⟨L,V,inferInstance,inferInstance,E,symm,ir,X,o,⟨e⟩⟩
  obtain ⟨I,iFinite,u,readA⟩ := orbit_bank_of_bounded_carrier X o e A a R nearA
  obtain ⟨J,jFinite,v,readB⟩ := orbit_bank_of_bounded_carrier X o e A' a' R' nearB
  let _ : Finite I := iFinite
  let _ : Finite J := jFinite
  have qsep : QuasiconvexSubgroupSeparability m :=
    fun S W qs => (quasiconvex_special_subgroup m model B W hyp S qs).2
  have sepA := double_product_separable m B hyp qsep (MulAction.stabilizer G A) _ qcA qcA
  have sepB := double_product_separable m B hyp qsep (MulAction.stabilizer G A') _ qcB qcB
  obtain ⟨N,below,construction⟩ := finite_cover_with_carrier_amalgam (geodesic X o)
    (developed_has_medians X o) C localHyp (marked_deck_isometric X o e) (developed_metric_proper X o)
    (marked_deck_transport_injective X o e) A A' cvA cvA' ⟨baseSite X o,base⟩ u v readA readB sepA sepB given
  let H := carrierJoin A A' N.toSubgroup
  let _ := MulAction.compHom (sites X o) H.subtype
  let S := ⋃ t : Node (G := H) A A', carrier A A' t
  obtain ⟨tree,qc⟩ := construction N.toSubgroup le_rfl
  obtain ⟨K,kFinite,w,read⟩ := finite_bank_of_amalgam_union A A' N u v readA readB
  let _ : Finite K := kFinite
  have same : orbitBank H w=S := read
  have start : baseSite X o∈S := by
    apply Set.mem_iUnion.mpr
    refine ⟨left A A' (1:H),?_⟩
    change baseSite X o∈(1:H) • A
    exact ⟨baseSite X o,base.1,one_smul H _⟩
  have pullQC : SetConvex D (orbitBank H w) (10*C) := same.symm ▸ qc
  obtain ⟨P,fP,p,atBase,loops_,sites_⟩ :=
    finite_model_of_based_orbit_hull X o e ir C (10*C) localHyp H w (same.symm ▸ start) pullQC
  refine ⟨N,below,tree,P,fP,p,atBase,loops_,?_,?_⟩
  · exact (congrArg (fun D => sites P.Y p=Subtype.val '' developedHull X o D) same).mp sites_
  · intro v hv
    have near := developed_hull_in_bounded_neighborhood X o C (10*C) localHyp S
      ⟨baseSite X o,start⟩ qc v hv
    simpa only [show C+10*C=11*C by omega] using near

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.finite_based_model_for_carrier_amalgam

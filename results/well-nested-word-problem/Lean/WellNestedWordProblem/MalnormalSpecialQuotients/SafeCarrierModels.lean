import WellNestedWordProblem.MalnormalSpecialQuotients.DevelopedCarrierAmalgam

/-! Carrier amalgams in an already chosen ambient cover. A uniform
radius bound allows the same based elevation to be kept in every
auxiliary model built in that cover. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.CarrierAmalgam
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G L V : Type} [GroupLaw G] [Fintype L] [Finite V] {E : L→L→Prop}
variable (X : Local E V) (o : V) (e : G≃*loops X o)

omit [Fintype L] [Finite V] in
def CarrierEmbeddedAt (N : Subgroup G) (A : Set (sites X o)) (R : ℕ) : Prop :=
  letI := markedDeckAction X o e
  ∀ g∈N, ∀ x∈A, ∀ y∈A, (metric X o).d x (g • y)≤R → g • A=A

omit [Fintype L] [Finite V] in
theorem no_short_move_in_carrier_join (N : Subgroup G) (A B P : Set (sites X o)) (R : ℕ)
    (safe : CarrierEmbeddedAt X o e N P R) :
    letI := markedDeckAction X o e
    let H := carrierJoin A B N
    letI := MulAction.compHom (sites X o) H.subtype
    NoShortCarrierMove (metric X o) H P R := by
  let _ := markedDeckAction X o e
  let H := carrierJoin A B N
  let _ := MulAction.compHom (sites X o) H.subtype
  change NoShortCarrierMove (metric X o) H P R
  intro g x hx y hy close
  exact safe g.val (carrier_join_le A B N g.property) x hx y hy close

omit [Fintype L] [Finite V] in
theorem carrier_join_keeps_both_restricted_stabilizers (N : Subgroup G) (A B : Set (sites X o)) :
    letI := markedDeckAction X o e
    let H := carrierJoin A B N
    letI := MulAction.compHom (sites X o) H.subtype
    (MulAction.stabilizer H A).map H.subtype=MulAction.stabilizer G A⊓N ∧
    (MulAction.stabilizer H B).map H.subtype=MulAction.stabilizer G B⊓N := by
  let _ := markedDeckAction X o e
  let H := carrierJoin A B N
  let _ := MulAction.compHom (sites X o) H.subtype
  have restrict (P : Set (sites X o)) (keep : MulAction.stabilizer G P⊓N≤H) :
      (MulAction.stabilizer H P).map H.subtype=MulAction.stabilizer G P⊓N := by
    ext g
    constructor
    · rintro ⟨h,fixed,rfl⟩
      exact ⟨fixed,carrier_join_le A B N h.property⟩
    · intro h
      exact ⟨⟨g,keep h⟩,h.1,rfl⟩
  exact ⟨restrict A le_sup_left,restrict B le_sup_right⟩

theorem finite_model_of_safe_carrier_pair {I J : Type} [Finite I] [Finite J]
    (C : ℕ) (hyp : Rips.FourPoint (metric X o) C) (ir : ∀ a, ¬E a a)
    (A B : Set (sites X o)) (cvA : Convex (metric X o) A) (cvB : Convex (metric X o) B)
    (start : baseSite X o∈A∩B) (N : FiniteIndexNormalSubgroup G)
    (safeA : CarrierEmbeddedAt X o e N.toSubgroup A (2*C))
    (safeB : CarrierEmbeddedAt X o e N.toSubgroup B (2*C)) (u : I→sites X o) (v : J→sites X o) :
    letI := markedDeckAction X o e
    orbitBank (MulAction.stabilizer G A) u=A → orbitBank (MulAction.stabilizer G B) v=B →
    let H := carrierJoin A B N.toSubgroup
    letI := MulAction.compHom (sites X o) H.subtype
    let S := ⋃ t : Node (G := H) A B, carrier A B t
    (incidence (G := H) A B).IsTree ∧
      ∃ P : Peripheral X, Finite P.W ∧ ∃ p : P.W, P.vertex p=o ∧
        loops P.Y p=H.map (inclusion X o e) ∧
        sites P.Y p=Subtype.val '' developedHull X o S ∧
        (∀ x∈developedHull X o S, ∃ y∈S, (metric X o).d x y≤Fintype.card L*(11*C)) := by
  let _ := markedDeckAction X o e
  intro readA readB
  let H := carrierJoin A B N.toSubgroup
  let _ := MulAction.compHom (sites X o) H.subtype
  let S := ⋃ t : Node (G := H) A B, carrier A B t
  have iso (g : H) (x y : sites X o) : (metric X o).d (g • x) (g • y)=(metric X o).d x y :=
    marked_deck_isometric X o e g.val x y
  obtain ⟨tree,qc⟩ := carrier_amalgam_is_tree_and_quasiconvex (geodesic X o)
    (developed_has_medians X o) C hyp iso A B cvA cvB ⟨baseSite X o,start⟩
    (carrier_join_generated A B N.toSubgroup)
    (no_short_move_in_carrier_join X o e N.toSubgroup A B A (2*C) safeA)
    (no_short_move_in_carrier_join X o e N.toSubgroup A B B (2*C) safeB)
  obtain ⟨K,fK,w,read⟩ := finite_bank_of_amalgam_union A B N u v readA readB
  let _ : Finite K := fK
  have origin : baseSite X o∈S := Set.mem_iUnion.mpr
    ⟨left A B (1:H),baseSite X o,start.1,one_smul H _⟩
  obtain ⟨P,finite,p,atBase,group_,sites_⟩ := finite_model_of_based_orbit_hull X o e ir
    C (10*C) hyp H w (read.symm ▸ origin) (read.symm ▸ qc)
  refine ⟨tree,P,finite,p,atBase,group_,?_,?_⟩
  · exact (congrArg (fun U => sites P.Y p=Subtype.val '' developedHull X o U) read).mp sites_
  · intro x hx
    have near := developed_hull_in_bounded_neighborhood X o C (10*C) hyp S ⟨baseSite X o,origin⟩ qc x hx
    simpa only [show C+10*C=11*C by omega] using near

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.carrier_join_keeps_both_restricted_stabilizers
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.finite_model_of_safe_carrier_pair

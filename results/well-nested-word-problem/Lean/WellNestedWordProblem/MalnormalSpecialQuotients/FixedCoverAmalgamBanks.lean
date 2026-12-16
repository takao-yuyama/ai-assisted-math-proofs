import WellNestedWordProblem.MalnormalSpecialQuotients.DeckActionsByHom
import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteIndexCarrierBanks
import WellNestedWordProblem.MalnormalSpecialQuotients.SafeCarrierModels

/-! In a fixed finite-index cover, a safe carrier amalgam has
a compact convex hull for the join of its two restricted
stabilizers. The fixed cover may be based and nonnormal. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

open scoped Pointwise
noncomputable section
variable {G W I : Type} [Group G] [MulAction G W]

theorem restrict_bank_to_invariant_carrier [Finite I]
    (P : Subgroup G) (u : I→W) (A : Set W) (inside : A⊆orbitBank P u)
    (stable : ∀ (g : P), ∀ x∈A, g.val • x∈A) :
    ∃ (J : Type) (_ : Finite J) (v : J→W), orbitBank P v=A := by
  let J := {i : I // u i∈A}
  refine ⟨J,inferInstance,fun i => u i.val,Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨i,g,rfl⟩
    exact stable g _ i.property
  · intro x hx
    obtain ⟨i,g,read⟩ := inside hx
    have member : u i∈A := by
      have inside := stable g⁻¹ x hx
      change g.val⁻¹ • x∈A at inside
      rwa [←read,inv_smul_smul] at inside
    exact ⟨⟨i,member⟩,g,read⟩

end

namespace ArtinWall

open scoped Pointwise
noncomputable section

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.CarrierAmalgam

section
variable {G L V I J : Type} [Group G] [Fintype L] {E : L→L→Prop}
variable (X : Local E V) (o : V) (f : G→*loops X o)

theorem convex_deck_hull_bank_in_fixed_cover [Finite I] [Finite J]
    (C : ℕ) (hyp : Rips.FourPoint (metric X o) C)
    (A B : Set (sites X o)) (cvA : Convex (metric X o) A) (cvB : Convex (metric X o) B)
    (contact : (A∩B).Nonempty) (N : Subgroup G) [N.FiniteIndex]
    (u : I→sites X o) (v : J→sites X o) :
    letI := deckActionByHom X o f
    EmbeddedCarrierInCover (metric X o) N A (2*C) →
    EmbeddedCarrierInCover (metric X o) N B (2*C) →
    orbitBank (MulAction.stabilizer G A) u=A → orbitBank (MulAction.stabilizer G B) v=B →
    let H := carrierJoin A B N
    letI := MulAction.compHom (sites X o) H.subtype
    let S := ⋃ t : Node (G := H) A B, carrier A B t
    let T := developedHull X o S
    A⊆T ∧ B⊆T ∧ (incidence (G := H) A B).IsTree ∧
      (∀ x∈T, ∃ g∈H, ∃ y∈A∪B, (metric X o).d x (g • y)≤Fintype.card L*(11*C)) ∧
      ∃ (P : Type) (_ : Finite P) (w : P→sites X o), orbitBank H w=T := by
  let _ := deckActionByHom X o f
  intro safeA safeB bankA bankB
  let H := carrierJoin A B N
  let _ := MulAction.compHom (sites X o) H.subtype
  let S := ⋃ t : Node (G := H) A B, carrier A B t
  let T := developedHull X o S
  let R := Fintype.card L*(11*C)
  have iso (g : H) (x y : sites X o) : (metric X o).d (g • x) (g • y)=(metric X o).d x y :=
    deck_action_by_hom_isometric X o f g.val x y
  obtain ⟨tree,qc⟩ := carrier_amalgam_is_tree_and_quasiconvex (geodesic X o)
    (developed_has_medians X o) C hyp iso A B cvA cvB contact
    (carrier_join_generated A B N)
    (fun g x hx y hy close => safeA g.val (carrier_join_le A B N g.property) x hx y hy close)
    (fun g x hx y hy close => safeB g.val (carrier_join_le A B N g.property) x hx y hy close)
  have AS : A⊆S := fun x hx => Set.mem_iUnion.mpr ⟨left A B (1:H),x,hx,one_smul _ _⟩
  have BS : B⊆S := fun x hx => Set.mem_iUnion.mpr ⟨right A B (1:H),x,hx,one_smul _ _⟩
  have close (x : sites X o) (hx : x∈T) : ∃ y∈S, (metric X o).d x y≤R := by
    have inside := (contact.mono Set.inter_subset_left).mono AS
    have near := developed_hull_in_bounded_neighborhood X o C (10*C) hyp S inside qc x hx
    simpa only [R,show C+10*C=11*C by omega] using near
  have translates (x : sites X o) (hx : x∈T) : ∃ g∈H, ∃ y∈A∪B, (metric X o).d x (g • y)≤R := by
    obtain ⟨y,hy,dist⟩ := close x hx
    obtain ⟨t,ht⟩ := Set.mem_iUnion.mp hy
    rcases every_node A B t with ⟨g,rfl⟩|⟨g,rfl⟩
    · obtain ⟨z,hz,rfl⟩ := (show y∈g • A from ht)
      exact ⟨g.val,g.property,z,Or.inl hz,dist⟩
    · obtain ⟨z,hz,rfl⟩ := (show y∈g • B from ht)
      exact ⟨g.val,g.property,z,Or.inr hz,dist⟩
  obtain ⟨I',finiteI,u',readA⟩ := finite_index_carrier_orbit_bank (MulAction.stabilizer G A) N u
  obtain ⟨J',finiteJ,v',readB⟩ := finite_index_carrier_orbit_bank (MulAction.stabilizer G B) N v
  let _ : Finite I' := finiteI
  let _ : Finite J' := finiteJ
  obtain ⟨P,finiteP,w,wBank⟩ :=
    orbit_bank_of_amalgam_union A B N u' v' (readA.trans bankA) (readB.trans bankB)
  let _ : Finite P := finiteP
  change orbitBank H w=S at wBank
  obtain ⟨Q,finiteQ,z,zBank⟩ := finite_orbit_bank_for_thickening
    (deck_action_by_hom_isometric X o f) (developed_metric_proper X o) H w R
  let _ : Finite Q := finiteQ
  have stable (g : H) (x : sites X o) (hx : x∈T) : g.val • x∈T := by
    refine deck_preserves_developed_hull X o S (f g.val) ?_ x hx
    intro y hy
    change g.val • y∈S
    rw [←wBank]
    exact orbit_bank_stable H w g (wBank.symm ▸ hy)
  have inside : T⊆orbitBank H z := by rw [zBank,wBank]; exact close
  exact ⟨AS.trans (subset_developed_hull X o S),BS.trans (subset_developed_hull X o S),
    tree,translates,restrict_bank_to_invariant_carrier H z T inside stable⟩

end

section
open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.CarrierAmalgam
attribute [local instance] Electric.Combing.toGroup

variable {G L V I J : Type} [GroupLaw G] [Fintype L] {E : L→L→Prop}
variable (X : Local E V) (o : V) (e : G≃*loops X o)

theorem convex_hull_bank_in_fixed_cover [Finite I] [Finite J]
    (C : ℕ) (hyp : Rips.FourPoint (metric X o) C)
    (A B : Set (sites X o)) (cvA : Convex (metric X o) A) (cvB : Convex (metric X o) B)
    (contact : (A∩B).Nonempty) (N : Subgroup G) [N.FiniteIndex]
    (safeA : CarrierEmbeddedAt X o e N A (2*C))
    (safeB : CarrierEmbeddedAt X o e N B (2*C)) (u : I→sites X o) (v : J→sites X o) :
    letI := markedDeckAction X o e
    orbitBank (MulAction.stabilizer G A) u=A → orbitBank (MulAction.stabilizer G B) v=B →
    let H := carrierJoin A B N
    letI := MulAction.compHom (sites X o) H.subtype
    let S := ⋃ t : Node (G := H) A B, carrier A B t
    let T := developedHull X o S
    A⊆T ∧ B⊆T ∧ (incidence (G := H) A B).IsTree ∧
      (∀ x∈T, ∃ g∈H, ∃ y∈A∪B, (metric X o).d x (g • y)≤Fintype.card L*(11*C)) ∧
      ∃ (P : Type) (_ : Finite P) (w : P→sites X o), orbitBank H w=T := by
  exact convex_deck_hull_bank_in_fixed_cover X o e.toMonoidHom C hyp A B cvA cvB contact N u v safeA safeB

end
end
end ArtinWall
end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.restrict_bank_to_invariant_carrier
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.convex_hull_bank_in_fixed_cover

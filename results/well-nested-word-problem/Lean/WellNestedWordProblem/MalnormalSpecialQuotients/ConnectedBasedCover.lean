import WellNestedWordProblem.MalnormalSpecialQuotients.DeckActionsByHom
import WellNestedWordProblem.MalnormalSpecialQuotients.ConnectedIntersectionsInduction

/-! A common protected carrier can be retained while ensuring
exact, connected intersections of a finite family of convex
carriers. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

open WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
noncomputable section
variable {G W I J : Type} [Group G] [MulAction G W]

theorem ExactOrbitIntersections.reindex
    {K : Subgroup G} {B : I→Set W} (h : ExactOrbitIntersections K B) (f : J→I) :
    ExactOrbitIntersections K (B ∘ f) := by
  let _ := MulAction.compHom W K.subtype
  let z := vertex (V := W) K
  intro S
  change carrierIntersection ((fun i => z '' B i) ∘ f) S=z '' carrierIntersection (B ∘ f) S
  rw [carrier_intersection_of_reindexed_family,carrier_intersection_of_reindexed_family]
  exact h (f '' S)

namespace ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.CarrierAmalgam
open scoped Pointwise

variable {L V : Type} [Fintype L] [Finite I] {E : L→L→Prop}
variable (X : Local E V) (o : V) (f : G→*loops X o)

theorem finite_cover_for_exact_convex_intersections
    (injective : Function.Injective f)
    (C : ℕ) (hyp : Rips.FourPoint (metric X o) C) (b : sites X o)
    (P : Set (sites X o)) (B : I→Set (sites X o))
    (base : b∈P) (contains : ∀ i, P⊆B i)
    (cvP : Convex (metric X o) P) (cvB : ∀ i, Convex (metric X o) (B i))
    (N : Subgroup G) [N.FiniteIndex] :
    letI := deckActionByHom X o f
    ConvexCarrierProductSeparable (G := G) (metric X o) →
    HasOrbitBank (MulAction.stabilizer G P) P →
    (∀ i, HasOrbitBank (MulAction.stabilizer G (B i)) (B i)) →
    (∀ i, MulAction.stabilizer G P⊓N≤MulAction.stabilizer G (B i)) →
    (∀ (x : sites X o) (g : G), g∈N → (metric X o).d x (g • x)≤2 → g • x=x) →
      ∃ K : Subgroup G, K.FiniteIndex ∧ K≤N ∧ MulAction.stabilizer G P⊓N≤K ∧
        ExactOrbitIntersections K B := by
  let _ := deckActionByHom X o f
  intro sep bankP bankB keepB short
  let P₀ := MulAction.stabilizer G P⊓N
  let D := metric X o
  have bank := restrict_orbit_bank_group (MulAction.stabilizer G P) N P bankP
  obtain ⟨I',fI',u,read⟩ := bank
  let _ : Finite I' := fI'
  have selfSep := sep P P P₀ P₀ ⟨b,base⟩ ⟨b,base⟩ cvP cvP ⟨I',fI',u,read⟩ ⟨I',fI',u,read⟩
  have iso := deck_action_by_hom_isometric X o f
  have proper := developed_metric_proper X o
  have free := deck_action_by_hom_free X o f injective
  obtain ⟨U,test⟩ := saturated_cover_for_no_short_carrier_moves iso proper free P₀ u 1 selfSep
  let H := N⊓saturation P₀ U
  have retain : P₀≤H := le_inf inf_le_right (subgroup_le_saturation _ _)
  have bB (i : I) := contains i base
  obtain ⟨N₀,index,keeps,below,prep⟩ := prepare_based_subfamily_intersections iso proper free B b bB
    cvB bankB sep (2*paddedAmalgamEmbeddingRadius L C 1) (paddedAmalgamPieceRadius L C 1)
    P₀ H retain keepB
  have hold (g : G) (hg : g∈N₀) (x : sites X o) (hx : x∈P) (y : sites X o) (hy : y∈P)
      (d : D.d x (g • y)≤1) : g • P=P :=
    (test g (below hg).2 x (read.symm ▸ hx) y (read.symm ▸ hy) d).1
  have core {J : Type} (B' : J→Set (sites X o)) (inc : ∀ i, P⊆B' i) : ExactOrbitIntersectionsAlong N₀ P B' := by
    let _ := MulAction.compHom (sites X o) N₀.subtype
    let z := vertex (V := sites X o) N₀
    intro J
    change z '' P∩carrierIntersection (fun i => z '' B' i) J=z '' (P∩carrierIntersection B' J)
    have physical : P⊆carrierIntersection B' J :=
      fun x hx => Set.mem_iInter.mpr (fun j => inc j.val hx)
    have quotient : z '' P⊆carrierIntersection (fun i => z '' B' i) J := by
      rintro _ ⟨x,hx,rfl⟩
      exact Set.mem_iInter.mpr (fun j => ⟨x,inc j.val hx,rfl⟩)
    rw [Set.inter_eq_left.mpr quotient,Set.inter_eq_left.mpr physical]
  let _ : Fintype I := Fintype.ofFinite I
  let k := (Fintype.equivFin I).symm
  obtain ⟨F,indexF,someBelow,preserved,full⟩ := exact_based_intersections_of_prepared_family X o f injective C hyp b
    (Fintype.card I) sep (B ∘ k) P N₀ index (fun i => bB (k i)) base (fun i => cvB (k i)) cvP
    (fun i => bankB (k i)) bankP hold (prep.reindex k)
    (fun x g hg d => short x g (below hg).1 d) (core (B ∘ k) (fun i => contains (k i)))
  have all := full.reindex k.symm
  have simplifies : (B ∘ k) ∘ k.symm=B := by
    funext i
    exact congrArg B (k.apply_symm_apply i)
  rw [simplifies] at all
  have keepN₀ : P₀≤MulAction.stabilizer G P⊓N₀ := le_inf inf_le_left keeps
  exact ⟨F,indexF,someBelow.trans (below.trans inf_le_left),keepN₀.trans preserved,all⟩

end ArtinWall
end
end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.finite_cover_for_exact_convex_intersections

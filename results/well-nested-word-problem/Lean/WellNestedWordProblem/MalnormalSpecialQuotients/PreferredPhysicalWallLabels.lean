import WellNestedWordProblem.MalnormalSpecialQuotients.PreferredBasedCarrierModel

/-! The preferred finite boundary identifies two physical tangents
exactly when its boundary deck group transports their walls. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot
open scoped Pointwise
attribute [local instance] deckWallAction
noncomputable section

variable {L V : Type} [Finite V] {E : L → L → Prop}
variable (X : Local E V) (o : V)
local instance instMulActionSubtypeArtinMemSubgroupLoopsElemSites_wNMSQTPreferredPhysicalWallLabels : MulAction (loops X o) (sites X o) := Development.deck X o

variable {J : Subgroup (Artin E)} [J.FiniteIndex] {A : Set (sites X o)}
variable (P : PreferredBasedCarrierModel X o J A) {root : baseSite X o∈A}
variable (C : PreferredCarrierCoordinates X o P root)

abbrev CarrierTangent (A : Set (sites X o)) :=
  Σ a : L, {d : DevelopedEdge X o a // d.initial∈A ∧ d.terminal∈A}

def tangentInitial (d : CarrierTangent X o A) : A := ⟨d.2.val.initial,d.2.property.1⟩
def tangentTerminal (d : CarrierTangent X o A) : A := ⟨d.2.val.terminal,d.2.property.2⟩

variable {X o}

omit [J.FiniteIndex] in
theorem preferredTangentEdge (d : CarrierTangent X o A) :
    P.model.Y.edge d.1 (C.site (tangentInitial X o d)) (C.site (tangentTerminal X o d)) :=
  (C.edges _ _ _).mpr ⟨_,_,rfl,rfl,d.2.val.advance⟩

def preferredTangentWall (d : CarrierTangent X o A) : Hyperplane P.model.Y :=
  wall P.model.Y d.1 (preferredTangentEdge P C d)

omit [J.FiniteIndex] in
theorem preferred_tangent_wall_maps_to_action_wall (d : CarrierTangent X o A) :
    mapWall P.model (preferredTangentWall P C d) = d.2.val.actionWall (cosetSheetBase J) := by
  rw [preferredTangentWall,map_wall_of_edge]
  symm
  exact actionWall_of_edge_projection X o (cosetSheetBase J) d.2.val
    (P.model.map_edge d.1 (preferredTangentEdge P C d)) (C.projection (tangentInitial X o d)).symm (C.projection (tangentTerminal X o d)).symm

omit [J.FiniteIndex] in
theorem preferred_tangent_wall_surjective : Function.Surjective (preferredTangentWall P C) := by
  intro h
  induction h using Quot.inductionOn with
  | _ ed =>
    obtain ⟨⟨a,u,v⟩,edge⟩ := ed
    obtain ⟨x,y,left,right,advance⟩ := (C.edges a u v).mp edge
    let d : DevelopedEdge X o a := ⟨x.val,y.val,advance,projects_edge X o a x.val y.val advance⟩
    refine ⟨⟨a,d,x.property,y.property⟩,?_⟩
    dsimp [preferredTangentWall,wall]
    exact congrArg (Quot.mk (opposite P.model.Y)) (Subtype.ext (Prod.ext rfl (Prod.ext left right)))

theorem preferred_tangent_wall_eq_iff_physical_orbit
    (exactWalls : ∀ (a : L) (u v : DevelopedEdge X o a), u.initial∈A → u.terminal∈A → v.initial∈A →
      u.actionWall (cosetSheetBase J)=v.actionWall (cosetSheetBase J) →
      ∃ k∈preferredBoundary X o J A, k • u.physicalWall=v.physicalWall)
    (u v : CarrierTangent X o A) :
    preferredTangentWall P C u=preferredTangentWall P C v ↔
      ∃ k∈preferredBoundary X o J A, k • u.2.val.physicalWall=v.2.val.physicalWall := by
  constructor
  · intro same
    have eq := congrArg (mapWall P.model) same
    rw [preferred_tangent_wall_maps_to_action_wall,preferred_tangent_wall_maps_to_action_wall] at eq
    obtain ⟨a,u,hu⟩ := u
    obtain ⟨b,v,hv⟩ := v
    have colours := congrArg (DoubleDot.color (basedModel X J)) eq
    change a=b at colours
    subst b
    exact exactWalls a u v hu.1 hu.2 hv.1 eq
  · rintro ⟨k,hk,move⟩
    apply P.wall_injective
    rw [preferred_tangent_wall_maps_to_action_wall,preferred_tangent_wall_maps_to_action_wall]
    obtain ⟨a,u,hu⟩ := u
    obtain ⟨b,v,hv⟩ := v
    have colours : a=b := congrArg Sigma.fst move
    subst b
    exact (coset_wall_eq_iff_deck_translate J u v).mpr ⟨k,hk.2,move⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.preferred_tangent_wall_eq_iff_physical_orbit

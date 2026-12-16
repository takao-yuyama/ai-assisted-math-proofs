import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinCosetWallFibers
import WellNestedWordProblem.MalnormalSpecialQuotients.WallBankPositiveEdges
import WellNestedWordProblem.MalnormalSpecialQuotients.QuotientFirstExit

/-! Geometry of one auxiliary wall model based at the fixed
boundary carrier, with the requirements stated in the same
coarse cover. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.CarrierAmalgam WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex
open scoped Pointwise
noncomputable section

variable {L V : Type} [Finite V] {E : L→L→Prop}
variable (X : Local E V) (o : V)

local instance instMulActionSubtypeArtinMemSubgroupLoopsElemSites_wNMSQTBasedWallAuxiliaryModel : MulAction (loops X o) (sites X o) := Development.deck X o
attribute [local instance] deckWallAction

variable {X o}

def DevelopedEdge.wallBank {a : L} (d : DevelopedEdge X o a) : Set (sites X o) :=
  positiveWallBank X o a (QuotientGroup.mk d.initial.val)

variable (X o)

structure BasedWallAuxiliary {a : L} (A : Set (sites X o)) (d : DevelopedEdge X o a)
    (N : Subgroup (loops X o)) (R : ℕ) where
  hull : Set (sites X o)
  base_inside : A⊆hull
  stable : ∀ g∈carrierJoin A d.wallBank N, ∀ x∈hull, g • x∈hull
  near : ∀ x∈hull, ∃ g∈N, ∃ y∈A∪d.wallBank, (metric X o).d x (g • y)≤R
  base_contacts : ∀ g∈N, (d.wallBank∩g • A).Nonempty →
    g∈(MulAction.stabilizer (loops X o) d.wallBank⊓N : Set (loops X o))*
      (MulAction.stabilizer (loops X o) A⊓N : Set (loops X o))
  wall_contacts : ∀ g∈N, (Superconvex.neighborhood (metric X o) A (2*R+1)∩g • d.wallBank).Nonempty →
    g∈(MulAction.stabilizer (loops X o) A⊓N : Set (loops X o))*
      (MulAction.stabilizer (loops X o) d.wallBank⊓N : Set (loops X o))

omit [Finite V] in
theorem wall_bank_contact_of_deck_wall_match {a : L} (u v : DevelopedEdge X o a) (k : loops X o)
    (physical : k • u.physicalWall=v.physicalWall) : v.initial∈k • u.wallBank := by
  let x := k⁻¹ • v.initial
  have eq : (⟨a,QuotientGroup.mk x.val⟩ : PhysicalWall E)=u.physicalWall := by
    calc
      _ = k⁻¹ • v.physicalWall := (deck_wall_at_origin X o k⁻¹ a v.initial).symm
      _ = _ := (congrArg (fun v : PhysicalWall E => (k⁻¹ : loops X o) • v) physical).symm.trans
        (inv_smul_smul k u.physicalWall)
  exact ⟨x,eq_of_heq (Sigma.mk.inj_iff.mp eq).2,smul_inv_smul k _⟩

theorem auxiliary_model_contains_contacting_elevation
    (J : Subgroup (Artin E)) [J.FiniteIndex]
    (N : Subgroup (loops X o)) (R : ℕ) (A : Set (sites X o)) {a : L}
    (d v : DevelopedEdge X o a) (B : BasedWallAuxiliary X o A d N R)
    (below : J.comap (loops X o).subtype≤N)
    (g : loops X o) (member : g∈N)
    (other : v.initial∈g • A)
    (shared : d.actionWall (cosetSheetBase J)=v.actionWall (cosetSheetBase J)) :
    let K := J.comap (loops X o).subtype
    letI := MulAction.compHom (sites X o) K.subtype
    let z := vertex (V := sites X o) K
    z '' (g • A)⊆z '' B.hull := by
  let K := J.comap (loops X o).subtype
  obtain ⟨k,hk,move⟩ := (coset_wall_eq_iff_deck_translate J d v).mp shared
  exact same_coarse_translate_in_auxiliary_image A d.wallBank B.hull K N below B.base_inside
    B.stable B.base_contacts g member ⟨k,hk⟩
    ⟨v.initial,wall_bank_contact_of_deck_wall_match X o d v k move,other⟩

theorem first_exit_supplies_edge_of_based_wall
    (J : Subgroup (Artin E)) [J.FiniteIndex]
    (N : Subgroup (loops X o)) (R : ℕ) (A : Set (sites X o)) {a : L}
    (d : DevelopedEdge X o a) (B : BasedWallAuxiliary X o A d N R)
    (below : J.comap (loops X o).subtype≤N)
    (keep : MulAction.stabilizer (loops X o) A⊓N≤J.comap (loops X o).subtype)
    (safe : ∀ g∈N, ∀ x∈A, ∀ y∈A, (metric X o).d x (g • y)≤2*R+1 → g • A=A)
    (x : sites X o) (outside : x∉Superconvex.neighborhood (metric X o) A R)
    (inside : x∈Superconvex.neighborhood (metric X o) A (R+1))
    (inModel : ∃ k : J.comap (loops X o).subtype, x∈k.val • B.hull) :
    ∃ u : DevelopedEdge X o a,
      d.actionWall (cosetSheetBase J)=u.actionWall (cosetSheetBase J) ∧
      (metric X o).d x u.initial≤R := by
  let K := J.comap (loops X o).subtype
  have iso (g : loops X o) (x y : sites X o) : (metric X o).d (g • x) (g • y)=(metric X o).d x y := by
    change size E ((g.val*x.val)⁻¹*(g.val*y.val))=size E (x.val⁻¹*y.val)
    simp [mul_assoc]
  obtain ⟨g,hg,y,hy,dist,near⟩ := first_exit_has_near_wall_translate
    A d.wallBank B.hull K N below R safe B.near iso outside inside inModel
  obtain ⟨k,eq⟩ := nearby_wall_translate_has_based_wall_orbit A d.wallBank K N (2*R+1) keep
    B.wall_contacts hg ⟨g • y,near,Set.smul_mem_smul_set hy⟩
  have insideBank : g • y∈k.val • d.wallBank := eq.symm ▸ Set.smul_mem_smul_set hy
  obtain ⟨p,hp,read⟩ := insideBank
  obtain ⟨v,origin_,physical⟩ := developed_edge_at_positive_wall_origin X o d p hp
  let u := v.deckTranslate k.val
  have originU : u.initial=g • y :=
    (congrArg (k.val • ·) origin_).trans read
  have translate : k.val • d.physicalWall=u.physicalWall :=
    (congrArg (k.val • ·) physical).symm
  exact ⟨u,(coset_wall_eq_iff_deck_translate J d u).mpr ⟨k.val,k.property,translate⟩,originU.symm ▸ dist⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.auxiliary_model_contains_contacting_elevation
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.first_exit_supplies_edge_of_based_wall

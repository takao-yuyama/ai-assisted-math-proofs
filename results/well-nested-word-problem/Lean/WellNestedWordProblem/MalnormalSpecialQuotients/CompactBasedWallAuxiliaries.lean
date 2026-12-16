import WellNestedWordProblem.MalnormalSpecialQuotients.BasedWallAuxiliaryModel
import WellNestedWordProblem.MalnormalSpecialQuotients.FixedCoverAmalgamBanks
import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteFamilyOrbitBanks
import WellNestedWordProblem.MalnormalSpecialQuotients.WallBankDeckOrbits

/-! The auxiliary hull of a wall and a boundary is compact
and convex in the chosen based cover, retaining the whole
restricted boundary group. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.CarrierAmalgam
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex
open scoped Pointwise
noncomputable section

variable {L V : Type} [Finite V] [Fintype L] {E : L→L→Prop}
variable (X : Local E V) (o : V)

local instance instMulActionSubtypeArtinMemSubgroupLoopsElemSites_wNMSQTCompactBasedWallAuxiliaries : MulAction (loops X o) (sites X o) := Development.deck X o

structure CompactBasedWallAuxiliary {a : L} (A : Set (sites X o))
    (d : DevelopedEdge X o a) (N : Subgroup (loops X o)) (R : ℕ) where
  model : BasedWallAuxiliary X o A d N R
  convex : Convex (metric X o) model.hull
  bank : HasOrbitBank (MulAction.stabilizer (loops X o) model.hull) model.hull
  keeps : MulAction.stabilizer (loops X o) A⊓N≤MulAction.stabilizer (loops X o) model.hull

theorem compact_auxiliary_for_safe_based_wall
    (C : ℕ) (hyp : Rips.FourPoint (metric X o) C)
    (A : Set (sites X o)) (convA : Convex (metric X o) A)
    (N : Subgroup (loops X o)) [N.FiniteIndex] {a : L} (d : DevelopedEdge X o a) (incident : d.initial∈A)
    (bankA : HasOrbitBank (MulAction.stabilizer (loops X o) A) A)
    (safeA : ∀ g∈N, ∀ x∈A, ∀ y∈A, (metric X o).d x (g • y)≤2*C → g • A=A)
    (safeWall : ∀ g∈N, ∀ x∈d.wallBank, ∀ y∈d.wallBank, (metric X o).d x (g • y)≤2*C →
      g • d.wallBank=d.wallBank)
    (R : ℕ) (big : Fintype.card L*(11*C)≤R)
    (base_contacts : ∀ g∈N, (d.wallBank∩g • A).Nonempty →
      g∈(MulAction.stabilizer (loops X o) d.wallBank⊓N : Set (loops X o))*
        (MulAction.stabilizer (loops X o) A⊓N : Set (loops X o)))
    (wall_contacts : ∀ g∈N, (Superconvex.neighborhood (metric X o) A (2*R+1)∩g • d.wallBank).Nonempty →
      g∈(MulAction.stabilizer (loops X o) A⊓N : Set (loops X o))*
        (MulAction.stabilizer (loops X o) d.wallBank⊓N : Set (loops X o))) :
    Nonempty (CompactBasedWallAuxiliary X o A d N R) := by
  let f := MonoidHom.id (loops X o)
  let B := d.wallBank
  let H := carrierJoin A B N
  let _ := MulAction.compHom (sites X o) H.subtype
  let S := ⋃ t : Node (G := H) A B, carrier A B t
  let T := developedHull X o S
  have point : d.initial∈B := rfl
  have convexB : Convex (metric X o) B := positive_wall_bank_convex X o a _
  obtain ⟨I,fI,u,readA⟩ := bankA
  let _ : Finite I := fI
  obtain ⟨J,fJ,v,readB⟩ := wall_bank_has_native_orbit_bank X o d
  let _ : Finite J := fJ
  obtain ⟨in_,_,_,near,F,fF,w,reads⟩ :=
    convex_deck_hull_bank_in_fixed_cover X o f C hyp A B convA convexB ⟨d.initial,incident,point⟩
      N u v safeA safeWall readA readB
  change orbitBank H w=T at reads
  have stability (g : loops X o) (hg : g∈H) (x : sites X o) (hx : x∈T) : g • x∈T := by
    rw [←reads]
    exact orbit_bank_stable H w ⟨g,hg⟩ (reads.symm ▸ hx)
  have inStabilizer : H≤MulAction.stabilizer (loops X o) T := by
    intro g hg
    apply Set.Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact stability g hg x hx
    · intro x hx
      exact ⟨g⁻¹ • x,stability _ (H.inv_mem hg) x hx,smul_inv_smul _ _⟩
  have fullBank : HasOrbitBank (MulAction.stabilizer (loops X o) T) T :=
    enlarge_orbit_bank_group inStabilizer
      (fun g hg x hx => (show g • T=T from hg) ▸ Set.smul_mem_smul_set hx) ⟨F,fF,w,reads⟩
  refine ⟨⟨⟨T,in_,stability,?_,base_contacts,wall_contacts⟩,convex_developed_hull X o S,fullBank,
    (show MulAction.stabilizer (loops X o) A⊓N≤H from le_sup_left).trans inStabilizer⟩⟩
  intro x hx
  obtain ⟨g,hg,y,hy,close⟩ := near x hx
  exact ⟨g,carrier_join_le A B N hg,y,hy,close.trans big⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.compact_auxiliary_for_safe_based_wall

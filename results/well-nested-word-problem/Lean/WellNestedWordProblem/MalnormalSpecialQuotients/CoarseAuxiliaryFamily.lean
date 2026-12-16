import WellNestedWordProblem.MalnormalSpecialQuotients.CompactBasedWallAuxiliaries
import WellNestedWordProblem.MalnormalSpecialQuotients.PreparedSubfamilyIntersections
import WellNestedWordProblem.MalnormalSpecialQuotients.CoarseWallSynchronism
import WellNestedWordProblem.MalnormalSpecialQuotients.IncidentWallBankRepresentatives

/-! Choose all compact auxiliary wall models in a common coarse
cover, preserving the given boundary and its incident wall
orbits. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.CarrierAmalgam
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex
open scoped Pointwise
attribute [local instance] deckWallAction
noncomputable section

variable {L V : Type} [Fintype L] [Finite V] {E : L→L→Prop}
variable (X : Local E V) (o : V)

local instance instMulActionSubtypeArtinMemSubgroupLoopsElemSites_wNMSQTCoarseAuxiliaryFamily : MulAction (loops X o) (sites X o) := Development.deck X o

theorem finite_coarse_family_of_wall_auxiliaries
    (C : ℕ) (hyp : Rips.FourPoint (metric X o) C)
    (productSep : ConvexCarrierProductSeparable (G := loops X o) (metric X o))
    (A : Set (sites X o)) (cvA : Convex (metric X o) A) (b : sites X o) (base : b∈A)
    (bankA : HasOrbitBank (MulAction.stabilizer (loops X o) A) A)
    (N₀ : Subgroup (loops X o)) [N₀.FiniteIndex]
    (safeA : ∀ g∈N₀, ∀ x∈A, ∀ y∈A, (metric X o).d x (g • y)≤2*C → g • A=A)
    (safeWall : ∀ (a : L) (d : DevelopedEdge X o a), ∀ g∈N₀, ∀ x∈d.wallBank, ∀ y∈d.wallBank,
      (metric X o).d x (g • y)≤2*C → g • d.wallBank=d.wallBank)
    (R : ℕ) (size_ : Fintype.card L*(11*C)≤R) :
    ∃ N : Subgroup (loops X o), N.FiniteIndex ∧ N≤N₀ ∧ MulAction.stabilizer (loops X o) A⊓N₀≤N ∧
      ∃ (I : Type) (_ : Finite I) (label : I→L) (d : ∀ i, DevelopedEdge X o (label i))
        (_ : ∀ i, CompactBasedWallAuxiliary X o A (d i) N R),
        ∀ (a : L) (v : DevelopedEdge X o a), v.initial∈A → v.terminal∈A →
          ∃ (i : I) (g : loops X o), g∈MulAction.stabilizer (loops X o) A⊓N ∧
            g • (d i).physicalWall=v.physicalWall := by
  classical
  let f := MonoidHom.id (loops X o)
  let P := MulAction.stabilizer (loops X o) A⊓N₀
  let D := metric X o
  let U := Superconvex.neighborhood D A (2*R+1)
  have iso := deck_action_by_hom_isometric X o f
  have free := deck_action_by_hom_free X o f (fun _ _ h => h)
  have known : HasOrbitBank P A := restrict_orbit_bank_group _ N₀ A bankA
  obtain ⟨I,fI,u,read⟩ := known
  let _ : Finite I := fI
  obtain ⟨J,fJ,label,d,sites_,represent⟩ := finite_wall_edge_orbits_of_carrier_bank X o A P u read
  let _ : Finite J := fJ
  let B (j : J) := (d j).wallBank
  let Q (j : J) := MulAction.stabilizer (loops X o) (B j)⊓N₀
  have banks (j : J) : HasOrbitBank (Q j) (B j) :=
    restrict_orbit_bank_group _ N₀ _ (wall_bank_has_native_orbit_bank X o (d j))
  have sep (j : J) : SubsetSeparable ((P : Set (loops X o))*(Q j : Set (loops X o))) :=
    productSep A (B j) P (Q j) ⟨b,base⟩ ⟨(d j).initial,rfl⟩ cvA
      (positive_wall_bank_convex X o (label j) _) ⟨I,fI,u,read⟩ (banks j)
  choose T fT samples reads using banks
  let _ : ∀ j, Finite (T j) := fT
  obtain ⟨K,fK,u',readU⟩ := finite_orbit_bank_for_thickening
    iso (developed_metric_proper X o) P u (2*R+1)
  let _ : Finite K := fK
  have needs : orbitBank P u'=U := readU.trans (congrArg (fun A => Superconvex.neighborhood D A (2*R+1)) read)
  have includes : A⊆U := fun x hx => ⟨x,hx,(D.refl _).le.trans (Nat.zero_le _)⟩
  obtain ⟨N,index,keep,below,factors⟩ := simultaneous_wall_contact_refinement
    T free N₀ A U B includes u' samples needs reads sep
  let _ : N.FiniteIndex := index
  have ready (i : J) : Nonempty (CompactBasedWallAuxiliary X o A (d i) N R) := by
    exact compact_auxiliary_for_safe_based_wall X o C hyp A cvA N (d i) (sites_ i).1 bankA
      (fun g hg => safeA g (below hg)) (fun g hg => safeWall (label i) (d i) g (below hg))
      R size_ (factors i).2 (factors i).1
  refine ⟨N,index,below,keep,J,fJ,label,d,fun i => Classical.choice (ready i),?_⟩
  intro a v left right
  obtain ⟨j,g,read⟩ := represent a v left right
  exact ⟨j,g.val,⟨g.property.1,keep g.property⟩,read⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.finite_coarse_family_of_wall_auxiliaries

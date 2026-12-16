import WellNestedWordProblem.MalnormalSpecialQuotients.BasedFamilyWallProjections
import WellNestedWordProblem.MalnormalSpecialQuotients.MatchedBoundaryNormalCovers
import WellNestedWordProblem.MalnormalSpecialQuotients.ShortLoopsInPreferredCovers

/-! Prepare a preferred boundary above an arbitrary sufficiently
deep subgroup of its marking, with trivial returns from every
other elevation in the chosen carrier family. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
open WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup deckWallAction
noncomputable section

variable {A H L V T I : Type} [GroupLaw A] [Group H] [Fintype L] [Finite V] [Finite I]
variable {E : L → L → Prop} {ev : T → A}
variable (X : Local E V) (o : V)
local instance instMulActionSubtypeArtinMemSubgroupLoopsElemSites_wNMSQTPreparedCommonBasedCarrier : MulAction (loops X o) (sites X o) := Development.deck X o

def boundaryGroupEquiv {Y : Set (sites X o)} (f : H →* loops X o) (inj : Function.Injective f)
    (range : f.range=MulAction.stabilizer (loops X o) Y) :
    H ≃* MulAction.stabilizer (loops X o) Y :=
  (MulEquiv.ofBijective f.rangeRestrict ⟨fun _ _ eq=>inj (congrArg Subtype.val eq),
    f.rangeRestrict_surjective⟩).trans (MulEquiv.subgroupCongr range)

variable (f : H →* loops X o) (Y : Set (sites X o))
variable (B : I → Set (sites X o))

structure PreparedCommonBasedCarrier (J : Subgroup (Artin E)) [J.FiniteIndex] (S : Subgroup H) where
  boundary : PreparedMarkedBoundary (H:=H) X o J
  groupMap : boundary.groupMap=f
  carrier : boundary.carrier=Y
  root : baseSite X o∈boundary.carrier
  coordinates : PreferredCarrierCoordinates X o boundary.preferred root
  trace : ∀ h, boundary.groupMap h∈basedDeck X o J ↔ h∈S
  exactWalls : ∀ (a : L) (u v : DevelopedEdge X o a), u.initial∈boundary.carrier →
    u.terminal∈boundary.carrier → v.initial∈boundary.carrier →
    u.actionWall (cosetSheetBase J)=v.actionWall (cosetSheetBase J) →
    ∃ k∈preferredBoundary X o J boundary.carrier, k • u.physicalWall=v.physicalWall
  short : ∀ {v : boundary.preferred.model.W} {g : Artin E},
    Path boundary.preferred.model.Y v g v → size E g≤4 → g=1
  other : ∀ i (g : loops X o), TrivialBasedWallProjection X o J boundary.carrier (g • B i)

set_option maxHeartbeats 1300000 in
theorem sufficiently_deep_preferred_boundary_is_preparable
    (e : A ≃* loops X o) (m : Marking ev) (C K : ℕ)
    (hyp : Rips.FourPoint (wordDistance m) C) (geo : Rips.FourPoint (metric X o) K)
    (symm : ∀ a b, E a b → E b a) (ir : ∀ a, ¬E a a)
    (inj : Function.Injective f) (range : f.range=MulAction.stabilizer (loops X o) Y)
    (cv : Convex (metric X o) Y) (root : baseSite X o∈Y)
    (bank : HasOrbitBank (MulAction.stabilizer (loops X o) Y) Y)
    (cvB : ∀ i, Convex (metric X o) (B i))
    (base : I→sites X o) (inBase : ∀ i,base i∈B i)
    (banks : ∀ i,HasOrbitBank (MulAction.stabilizer (loops X o) (B i)) (B i))
    (almost : ∀ g : loops X o,
      let P := MulAction.stabilizer (loops X o) Y
      Infinite (P⊓P.map (MulAut.conj g).toMonoidHom : Subgroup (loops X o)) → g∈P)
    (mixed : ∀ i (g : loops X o), ¬ Infinite (MulAction.stabilizer (loops X o) Y⊓
      (MulAction.stabilizer (loops X o) (B i)).map (MulAut.conj g).toMonoidHom : Subgroup (loops X o))) :
    ∃ depth : FiniteIndexNormalSubgroup H, ∀ S : Subgroup H, S.FiniteIndex → S≤depth.toSubgroup →
      ∃ J : Subgroup (Artin E), ∃ _ : J.FiniteIndex, Nonempty (PreparedCommonBasedCarrier X o f Y B J S) := by
  let P := MulAction.stabilizer (loops X o) Y
  let mark := boundaryGroupEquiv X o f inj range
  obtain ⟨N,_,short⟩ := normal_artin_kernel_excludes_short_loops_in_based_covers X 4
    (FiniteIndexNormalSubgroup.ofSubgroup (⊤ : Subgroup (Artin E)))
  obtain ⟨depth,build⟩ := finite_based_cover_realizes_deep_boundary_with_malnormal_family X o e
    m C K hyp geo symm ir Y cv (baseSite X o) root bank B cvB base inBase banks almost mixed N
  refine ⟨depth.comap mark.toMonoidHom,fun S idx below=>?_⟩
  let _ := idx
  let S' := S.map mark.toMonoidHom
  have small : S'≤depth.toSubgroup := Subgroup.map_le_iff_le_comap.mpr below
  have index : S'.FiniteIndex := Subgroup.FiniteIndex.map_of_surjective S mark.surjective
  obtain ⟨J,idxJ,toN,hTrace,exact_,safe,self,other⟩ := build S' index small
  let _ := idxJ
  obtain ⟨model,⟨coords⟩⟩ :=
    preferred_based_model_with_coordinates X o ir Y cv root bank safe exact_
  let W : PreparedMarkedBoundary (H:=H) X o J := {
    groupMap := f
    carrier := Y
    stabilizer := range
    base := baseSite X o
    base_inside := root
    convex := cv
    distinct := self
    preferred := model }
  refine ⟨J,idxJ,⟨{
    boundary := W
    groupMap := rfl
    carrier := rfl
    root := root
    coordinates := coords
    trace := ?_
    exactWalls := exact_
    short := short J toN model.model
    other := other }⟩⟩
  intro h
  change mark h ∈ (basedDeck X o J).comap P.subtype ↔ h∈S
  rw [hTrace]
  change h∈S'.comap mark.toMonoidHom ↔ h∈S
  rw [Subgroup.comap_map_eq_self_of_injective mark.injective]

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.sufficiently_deep_preferred_boundary_is_preparable

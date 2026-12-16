import WellNestedWordProblem.MalnormalSpecialQuotients.ConnectedBasedCover
import WellNestedWordProblem.MalnormalSpecialQuotients.CompactBasedWallAuxiliaries
import WellNestedWordProblem.MalnormalSpecialQuotients.SameFiberNarrowProjection
import WellNestedWordProblem.MalnormalSpecialQuotients.BasedCosetDeckRealization

/-! A single based cover connects the finite auxiliary family,
retains the boundary, and gives narrow common-wall sets for
distinct fine lifts in the same coarse fibre. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge
open scoped Pointwise
attribute [local instance] deckWallAction
noncomputable section

variable {L V I : Type} [Fintype L] [Finite V] [Finite I] {E : L→L→Prop}
variable (X : Local E V) (o : V)

local instance instMulActionSubtypeArtinMemSubgroupLoopsElemSites_wNMSQTSameFibreWallCover : MulAction (loops X o) (sites X o) := Development.deck X o

theorem finite_based_cover_for_same_coarse_narrowness
    (C : ℕ) (hyp : Rips.FourPoint (metric X o) C)
    (sep : ConvexCarrierProductSeparable (G := loops X o) (metric X o))
    (N : Subgroup (loops X o)) [N.FiniteIndex]
    (coarseArtin : FiniteIndexNormalSubgroup (Artin E)) (inside : N≤coarseArtin.toSubgroup.comap (loops X o).subtype)
    (freeShort : ∀ (x : sites X o) (g : loops X o), g∈N → (metric X o).d x (g • x)≤2 → g • x=x)
    (R : ℕ) (A : Set (sites X o)) (convex : Convex (metric X o) A)
    (b : sites X o) (base : b∈A) (bank : HasOrbitBank (MulAction.stabilizer (loops X o) A) A)
    (given : Subgroup (loops X o)) [given.FiniteIndex] (refines : given≤N)
    (retains : MulAction.stabilizer (loops X o) A⊓N≤given)
    (safe : ∀ g∈N, ∀ x∈A, ∀ y∈A, (metric X o).d x (g • y)≤2*R+1 → g • A=A)
    (label : I→L) (d : ∀ i, DevelopedEdge X o (label i))
    (models : ∀ i, CompactBasedWallAuxiliary X o A (d i) N R)
    (represent : ∀ (a : L) (v : DevelopedEdge X o a), v.initial∈A → v.terminal∈A →
      ∃ (i : I) (k : loops X o), k∈MulAction.stabilizer (loops X o) A⊓N ∧ k • (d i).physicalWall=v.physicalWall) :
    ∃ J : Subgroup (Artin E), J.FiniteIndex ∧ J≤coarseArtin.toSubgroup ∧
      J.comap (loops X o).subtype≤given ∧ MulAction.stabilizer (loops X o) A⊓N≤J.comap (loops X o).subtype ∧
      ∀ g∈N, (∀ k∈J.comap (loops X o).subtype, (k*g) • A≠A) →
        NarrowActionWalls X o (cosetSheetBase J) (2*R)
          (actionCarrierWalls X o (cosetSheetBase J) A∩actionCarrierWalls X o (cosetSheetBase J) (g • A)) := by
  let f := MonoidHom.id (loops X o)
  let B (i : I) := (models i).model.hull
  obtain ⟨K,index,below,keep,exact_⟩ := finite_cover_for_exact_convex_intersections X o f (fun _ _ h => h) C hyp b A B
    base (fun i => (models i).model.base_inside) convex (fun i => (models i).convex) given
    sep bank (fun i => (models i).bank)
    (fun i _ hx => (models i).keeps ⟨hx.1,refines hx.2⟩)
    (fun x g hg h => freeShort x g (refines hg) h)
  let _ : K.FiniteIndex := index
  have keepAll : MulAction.stabilizer (loops X o) A⊓N≤K :=
    fun _ hx => keep ⟨hx.1,retains hx⟩
  have kerArtin : K.map (loops X o).subtype≤coarseArtin.toSubgroup := by
    rintro _ ⟨x,hx,rfl⟩
    exact inside (refines (below hx))
  obtain ⟨J,finite,finer,same⟩ := based_artin_coset_cover_realizes_deck_group X o K coarseArtin kerArtin
  let _ : J.FiniteIndex := finite
  refine ⟨J,finite,finer,same.symm ▸ below,same.symm ▸ keepAll,?_⟩
  let _ := MulAction.compHom (sites X o) K.subtype
  let z := vertex (V := sites X o) K
  have each (i j : I) : (((developedGraph X o).map z).induce (z '' B i∩z '' B j)).Preconnected := by
    have tested := exact_ {i,j}
    change carrierIntersection (fun k => z '' B k) {i,j}=z '' carrierIntersection B {i,j} at tested
    rw [carrier_intersection_of_pair,carrier_intersection_of_pair] at tested
    rw [tested]
    exact projected_induced_preconnected z (convex_developed_graph_connected X o _ (fun x hx y hy w bt =>
      ⟨(models i).convex x hx.1 y hy.1 w bt,(models j).convex x hx.2 y hy.2 w bt⟩))
  exact same_coarse_fiber_is_narrow_of_connected_auxiliaries X o J N R A (same.symm ▸ below.trans refines)
    (same.symm ▸ keepAll) safe b base label d (fun i => (models i).model) represent (same.symm ▸ each)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.finite_based_cover_for_same_coarse_narrowness

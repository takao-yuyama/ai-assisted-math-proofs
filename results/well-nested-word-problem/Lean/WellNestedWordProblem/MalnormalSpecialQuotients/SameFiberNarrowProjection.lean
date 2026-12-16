import WellNestedWordProblem.MalnormalSpecialQuotients.SameFiberWallNearness
import WellNestedWordProblem.MalnormalSpecialQuotients.NarrowBasedCoverProjection
import WellNestedWordProblem.MalnormalSpecialQuotients.IncidentWallBankRepresentatives

/-! The simultaneous intersection requirement on the auxiliary
models suffices for narrowness in every distinct fine elevation
of the same coarse boundary. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore
open scoped Pointwise
noncomputable section

variable {L V I : Type} [Finite V] {E : L→L→Prop}
variable (X : Local E V) (o : V)

local instance instMulActionSubtypeArtinMemSubgroupLoopsElemSites_wNMSQTSameFibreNarrowProjection : MulAction (loops X o) (sites X o) := Development.deck X o
attribute [local instance] deckWallAction

theorem same_coarse_fiber_is_narrow_of_connected_auxiliaries
    (J : Subgroup (Artin E)) [J.FiniteIndex]
    (N : Subgroup (loops X o)) (R : ℕ) (A : Set (sites X o))
    (below : J.comap (loops X o).subtype≤N)
    (keep : MulAction.stabilizer (loops X o) A⊓N≤J.comap (loops X o).subtype)
    (safe : ∀ g∈N, ∀ x∈A, ∀ y∈A, (metric X o).d x (g • y)≤2*R+1 → g • A=A)
    (b : sites X o) (hb : b∈A) (label : I→L)
    (d : ∀ i, DevelopedEdge X o (label i))
    (models : ∀ i, BasedWallAuxiliary X o A (d i) N R)
    (represent : ∀ (a : L) (v : DevelopedEdge X o a), v.initial∈A → v.terminal∈A →
      ∃ (i : I) (k : loops X o), k∈MulAction.stabilizer (loops X o) A⊓N ∧ k • (d i).physicalWall=v.physicalWall) :
    let K := J.comap (loops X o).subtype
    letI := MulAction.compHom (sites X o) K.subtype
    let z := vertex (V := sites X o) K
    (∀ i j, (((developedGraph X o).map z).induce (z '' (models i).hull∩z '' (models j).hull)).Preconnected) →
    ∀ g∈N, (∀ k∈K, (k*g) • A≠A) →
      NarrowActionWalls X o (cosetSheetBase J) (2*R)
        (actionCarrierWalls X o (cosetSheetBase J) A∩actionCarrierWalls X o (cosetSheetBase J) (g • A)) := by
  let K := J.comap (loops X o).subtype
  let _ := MulAction.compHom (sites X o) K.subtype
  let z := vertex (V := sites X o) K
  let s := cosetSheetBase J
  change (∀ i j, (((developedGraph X o).map z).induce
    (z '' (models i).hull∩z '' (models j).hull)).Preconnected) → _
  intro connected g hg distinct
  have facts (w : Hyperplane (actionCover X (Artin E⧸J)))
      (hw : w∈actionCarrierWalls X o s A∩actionCarrierWalls X o s (g • A)) :
      ∃ i, ∃ v : DevelopedEdge X o (label i),
        v.initial∈g • A ∧ (d i).actionWall s=w ∧ v.actionWall s=w := by
    obtain ⟨⟨a,u,atA,atA',readA⟩,c,v,atB,_,readB⟩ := hw
    obtain ⟨i,k,hk,phys⟩ := represent a u atA atA'
    have colourEq : label i=a := congrArg Sigma.fst phys
    subst a
    have projected : (d i).actionWall s=w :=
      ((coset_wall_eq_iff_deck_translate J (d i) u).mpr ⟨k,keep hk,phys⟩).trans readA
    have vColor : c=label i := congrArg (DoubleDot.color (actionCover X (Artin E⧸J))) (readB.trans projected.symm)
    subst c
    exact ⟨i,v,atB,projected,readB⟩
  intro first hfirst second hsecond
  obtain ⟨i,v₁,other₁,r₁,vread₁⟩ := facts first hfirst
  obtain ⟨j,v₂,other₂,r₂,vread₂⟩ := facts second hsecond
  obtain ⟨u₁,u₂,read₁,read₂,near⟩ := same_coarse_common_action_walls_near X o J N R A below keep safe
    g hg distinct b hb (d i) v₁ (d j) v₂ (models i) (models j) other₁ other₂ (r₁.trans vread₁.symm)
    (r₂.trans vread₂.symm) (connected i j)
  exact ⟨label i,label j,u₁,u₂,read₁.trans r₁,read₂.trans r₂,near⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.same_coarse_fiber_is_narrow_of_connected_auxiliaries

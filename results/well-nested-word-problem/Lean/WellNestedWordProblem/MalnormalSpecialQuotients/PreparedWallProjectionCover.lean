import WellNestedWordProblem.MalnormalSpecialQuotients.CoarseAuxiliaryFamily
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinUniformCarrierSeparation
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinRefinesDeckCover

/-! The common coarse preparation for protected wall projections.
The two spreading Artin quotients can be chosen beforehand. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge
open scoped Pointwise
noncomputable section

variable {L V : Type} [Fintype L] [Finite V] {E : L→L→Prop}
variable (X : Local E V) (o : V)
local instance instMulActionSubtypeArtinMemSubgroupLoopsElemSites_wNMSQTPreparedWallProjectionCover : MulAction (loops X o) (sites X o) := Development.deck X o
attribute [local instance] deckWallAction

theorem uniform_artin_cover_for_wall_projection
    (C : ℕ) (sep : ConvexCarrierProductSeparable (G := loops X o) (metric X o))
    (A : Set (sites X o)) (convex : Convex (metric X o) A)
    (b : sites X o) (at₀ : b∈A)
    (bank : HasOrbitBank (MulAction.stabilizer (loops X o) A) A)
    (R : ℕ) (given : FiniteIndexNormalSubgroup (Artin E)) :
    ∃ N₀ : FiniteIndexNormalSubgroup (Artin E), N₀.toSubgroup≤given.toSubgroup ∧
      let Q := N₀.toSubgroup.comap (loops X o).subtype
      (∀ x : sites X o, ∀ g∈Q, (metric X o).d x (g • x)≤2 → g • x=x) ∧
      (∀ g∈Q, ∀ x∈A, ∀ y∈A, (metric X o).d x (g • y)≤ max (2*C) (2*R+1) → g • A=A) ∧
      (∀ (a : L) (d : DevelopedEdge X o a), ∀ g∈Q,
        ∀ x∈d.wallBank, ∀ y∈d.wallBank, (metric X o).d x (g • y)≤2*C → g • d.wallBank=d.wallBank) := by
  let f := MonoidHom.id (loops X o)
  let D := metric X o
  let S := max (2*C) (2*R+1)
  let P := MulAction.stabilizer (loops X o) A
  obtain ⟨N₂,low₂,wallSafe⟩ := finite_normal_artin_kernel_for_wall_banks X o (2*C) given
  obtain ⟨N₃,low₃,noShort⟩ := finite_normal_artin_kernel_for_short_deck_displacement X o 2 N₂
  have iso := deck_action_by_hom_isometric X o f
  have free := deck_action_by_hom_free X o f (fun _ _ h => h)
  have sepA := sep A A P P ⟨b,at₀⟩ ⟨b,at₀⟩ convex convex bank bank
  have samples := bank
  obtain ⟨I,fI,u,read⟩ := samples
  let _ : Finite I := fI
  obtain ⟨K,_,tests⟩ := finite_cover_for_no_short_carrier_moves iso (developed_metric_proper X o)
    free P u S sepA (FiniteIndexNormalSubgroup.ofSubgroup (⊤ : Subgroup (loops X o)))
  obtain ⟨N₀,below₀,restrict_⟩ := artin_cover_refines_finite_deck_cover X o K N₃
  let Q := N₀.toSubgroup.comap (loops X o).subtype
  have safeA (g : loops X o) (hg : g∈Q) (x : sites X o) (hx : x∈A)
      (y : sites X o) (hy : y∈A) (dist : D.d x (g • y)≤S) : g • A=A :=
    tests g (restrict_ hg) x (read.symm ▸ hx) y (read.symm ▸ hy) dist
  have walls (a : L) (d : DevelopedEdge X o a) (g : loops X o) (hg : g∈Q)
      (x : sites X o) (hx : x∈d.wallBank) (y : sites X o) (hy : y∈d.wallBank)
      (near : D.d x (g • y)≤2*C) : g • d.wallBank=d.wallBank :=
    wallSafe a d g (low₃ (below₀ hg)) x hx y hy near
  have short (x : sites X o) (g : loops X o) (hg : g∈Q) (dist : D.d x (g • x)≤2) : g • x=x := by
    obtain rfl : g=1 := noShort g (below₀ hg) x dist
    exact one_smul _ _
  exact ⟨N₀,below₀.trans (low₃.trans low₂),short,safeA,walls⟩

theorem prepare_coarse_cover_for_wall_projection
    (C : ℕ) (hyp : Rips.FourPoint (metric X o) C)
    (sep : ConvexCarrierProductSeparable (G := loops X o) (metric X o))
    (A : Set (sites X o)) (convex : Convex (metric X o) A)
    (x₀ : sites X o) (at₀ : x₀∈A)
    (bank : HasOrbitBank (MulAction.stabilizer (loops X o) A) A)
    (R : ℕ) (size_ : Fintype.card L*(11*C)≤R)
    (given : FiniteIndexNormalSubgroup (Artin E)) :
    ∃ N₀ : FiniteIndexNormalSubgroup (Artin E), N₀.toSubgroup≤given.toSubgroup ∧
      ∃ N : Subgroup (loops X o), N.FiniteIndex ∧ N≤N₀.toSubgroup.comap (loops X o).subtype ∧
        MulAction.stabilizer (loops X o) A⊓N₀.toSubgroup.comap (loops X o).subtype≤N ∧
      (∀ x : sites X o, ∀ g∈N, (metric X o).d x (g • x)≤2 → g • x=x) ∧
      (∀ g∈N, ∀ x∈A, ∀ y∈A, (metric X o).d x (g • y)≤2*R+1 → g • A=A) ∧
      ∃ (I : Type) (_ : Finite I) (label : I→L) (d : ∀ i, DevelopedEdge X o (label i))
        (_ : ∀ i, CompactBasedWallAuxiliary X o A (d i) N R),
        ∀ (a : L) (u : DevelopedEdge X o a), u.initial∈A → u.terminal∈A →
          ∃ (i : I) (k : loops X o), k∈MulAction.stabilizer (loops X o) A⊓N ∧
            k • (d i).physicalWall=u.physicalWall := by
  obtain ⟨N₀,small,short,safeA,walls⟩ :=
    uniform_artin_cover_for_wall_projection X o C sep A convex x₀ at₀ bank R given
  let Q := N₀.toSubgroup.comap (loops X o).subtype
  obtain ⟨N,index,below,keep,I,fI,label,d,models,reps⟩ := finite_coarse_family_of_wall_auxiliaries
    X o C hyp sep A convex x₀ at₀ bank Q
    (fun g hg x hx y hy h => safeA g hg x hx y hy (h.trans (le_max_left ..))) walls R size_
  exact ⟨N₀,small,N,index,below,keep,
    fun x g hg h => short x g (below hg) h,
    fun g hg x hx y hy h => safeA g (below hg) x hx y hy (h.trans (le_max_right ..)),
    I,fI,label,d,models,reps⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.prepare_coarse_cover_for_wall_projection

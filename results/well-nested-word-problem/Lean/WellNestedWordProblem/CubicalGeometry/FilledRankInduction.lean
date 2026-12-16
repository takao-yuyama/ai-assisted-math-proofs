import WellNestedWordProblem.CubicalGeometry.RelativeWallMarkedSpace
import WellNestedWordProblem.CubicalGeometry.RelativeSeedRank
import WellNestedWordProblem.CubicalGeometry.ProperCocompactWallData
import WellNestedWordProblem.CubicalGeometry.FilledColorDetection

/-! Descend in cubical rank by recubulating each bank
stabilizer with its relative wall seeds. The induction uses
the same combination and filling inputs in every dimension. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling WellNestedWordProblem.Geometry
attribute [local instance] Electric.Combing.toGroup
set_option maxHeartbeats 5700000
noncomputable section

section
variable {G : Type} [GroupLaw G] {seeds : List (Set G)}
variable (disc : Discrete seeds) (K : Subgroup G) [K.Normal] (loops : CubicalOrbitLoops seeds disc K)
local notation "Quo" => (G⧸K)
local notation "E" => (FilledOrbitGerm disc K)
local notation "W" => (FilledWall disc K loops)
local notation "O" => (FilledOrientedWall disc K loops)
local notation "Orient" => (orientedWallOfFilledGerm disc K loops)
local notation "Forget" => (unorientedFilledWall disc K loops)
local instance instMulActionQuotientSubgroupFilledWall_wNCubeFilledRankInduction : MulAction Quo W := filledWallAction disc K loops
local instance instMulActionQuotientSubgroupElemSetFilledOrbitVertexFilledOrientedWall_wNCubeFilledRankInduction : MulAction Quo O := filledOrientedWallAction disc K loops

theorem filled_wall_models_from_oriented (model : ∀ f : E,VirtualFiniteSpecialModel (filledBankGroup disc K loops f)) :
    ∀ w : W,VirtualFiniteSpecialModel (MulAction.stabilizer Quo w) := by
  intro w
  obtain ⟨u,rfl⟩ := Quotient.mk_surjective w
  obtain ⟨f,align⟩ := u.property
  obtain rfl : Orient f=u := Subtype.ext align
  let A := filledBankGroup disc K loops f
  let B := MulAction.stabilizer Quo (Forget (Orient f))
  let C := filledCoorientationSubgroup disc K loops (Orient f)
  let _ : C.FiniteIndex := filled_coorientation_subgroup_finite_index disc K loops (Orient f)
  have into : A≤B := by
    intro g fix
    change g • Forget (Orient f)=Forget (Orient f)
    rw [←unoriented_filled_wall_moves,show g • Orient f=Orient f from fix]
  let e : A≃*C :=
    { toFun := fun g=>⟨⟨g.val,into g.property⟩,g.property⟩
      invFun := fun g=>⟨g.val.val,g.property⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_mul' _ _ := rfl }
  exact virtual_model_of_finite_index (G:=B) C (model_transport e (model f))
end

/-- The dimension-indexed conclusion includes finite separation for
all original cell images as well as a virtual special model. -/
def FilledRankGivesCoverAndModel (d : ℕ) : Prop :=
  ∀ {G : Type} [GroupLaw G] {seeds : List (Set G)}
    (disc : Discrete seeds) (K : Subgroup G) [K.Normal] (_loops : CubicalOrbitLoops seeds disc K)
    (_L : LocalFamily seeds) (_geometry : FilledSquareGeometry disc K) (_embed : CellsEmbedded seeds K)
    (_images : ∀ c : Finset (Orientation seeds),Good c→Finite ((stabilizer c).map (QuotientGroup.mk' K))),
    (∀ A : Finset (FilledOrbitGerm disc K),
      (∀ x∈A,∀ y∈A,x≠y→FilledCornerTouch disc K x y)→A.card≤d) →
    letI : GroupLaw (G⧸K) := WNPlane.projectLaw _
    ∀ {T : Type} {ev : T→G⧸K} (m : MullerSchupp.CenterGeometry.Marking ev) (C : ℕ),Rips.FourPoint (wordDistance m) C →
      (∃ N : FiniteIndexNormalSubgroup (G⧸K),∀ c : Finset (Orientation seeds),Good c →
        ∀ a∈(stabilizer c).map (QuotientGroup.mk' K),a∈N → a=1) ∧ VirtualFiniteSpecialModel (G⧸K)

theorem filled_rank_gives_cover_and_model (fill : SpecialModelFilling) (combine : AlmostMalnormalTreeCombination) :
    ∀ d : ℕ,FilledRankGivesCoverAndModel d := by
  classical
  intro d
  induction d using Nat.strong_induction_on with
  | h d below =>
    intro G law seeds disc K normal loops L geometry embed images rank
    let _ : GroupLaw (G⧸K) := WNPlane.projectLaw _
    intro T ev m C hyp
    apply filled_special_wall_groups_give_cover_and_model disc K loops fill combine L geometry embed images m C hyp
    apply filled_wall_models_from_oriented disc K loops
    intro f
    let J := filledBankGroup disc K loops f
    let nativeGroup : Group J := inferInstance
    let bankLaw : GroupLaw J := @WNPlane.projectLaw J nativeGroup
    let _ : GroupLaw J := bankLaw
    let A := filledWallBank disc K loops f
    let o : A := ⟨filledGermSource disc K f,⟨f,rfl,rfl⟩⟩
    obtain ⟨s,ds,proper,sides⟩ := filled_bank_has_proper_relative_seeds disc K loops L images geometry embed f o
    obtain ⟨P,gen,n,C₀,hyperbolic⟩ := filled_bank_group_hyperbolic_marking disc K loops L images geometry embed f o m C hyp
    obtain ⟨R,qc⟩ := filled_relative_seed_halves_uniformly_quasiconvex disc K loops L images geometry embed
      f o n C₀ hyperbolic s (by
        intro U hu
        obtain ⟨e,_,_,reads⟩ := sides U hu
        exact ⟨e,reads⟩)
    obtain ⟨⟨L'⟩,smallCells⟩ := proper_cocompact_principal_wall_family s n C₀ R hyperbolic ds proper qc
    let projectedGroup : Group J := @Electric.Combing.toGroup J bankLaw
    let _ : Group J := projectedGroup
    let N : @Subgroup J projectedGroup := ⊥
    let _ : N.Normal := inferInstanceAs ((⊥ : Subgroup J).Normal)
    let _ : GroupLaw (J⧸N) := WNPlane.projectLaw _
    let equiv : J⧸N ≃* J := QuotientGroup.quotientBot
    have cells (c : Finset (Orientation s)) (good : Good c) :
        Finite ((stabilizer c).map (QuotientGroup.mk' N)) := by
      let _ : Finite (stabilizer c) := smallCells c good
      exact Finite.of_surjective _ ((QuotientGroup.mk' N).subgroupMap_surjective (stabilizer c))
    have cellEmbed : CellsEmbedded s N := trivial_filling_embeds_cells
    have chart : FilledSquareGeometry ds N := filledSquareGeometryOfFlag ds N cellEmbed
      (trivial_filling_link_flag ds) (trivial_filling_unique_clique ds 2)
    have smallRank := filled_relative_seed_rank_lt disc K loops geometry embed f o d rank ds sides
    have drops : d-1<d := by
      have positive := smallRank ∅ (by simp)
      simp only [Finset.card_empty] at positive
      omega
    have reduced := below (d-1) drops ds N (trivial_filling_cubical_loops ds) L' chart cellEmbed cells
      (fun B clique=>by have h := smallRank B clique;omega)
      (markingAlongEquiv n equiv.symm) C₀ (four_point_marking_along_equiv n equiv.symm C₀ hyperbolic)
    have transported : @VirtualFiniteSpecialModel J projectedGroup := model_transport equiv reduced.2
    have sameGroup : projectedGroup=nativeGroup := Group.ext rfl
    rw [sameGroup] at transported
    exact transported

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_rank_gives_cover_and_model

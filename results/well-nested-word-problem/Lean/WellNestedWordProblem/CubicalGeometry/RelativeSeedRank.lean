import WellNestedWordProblem.CubicalGeometry.RelativeBankRank
import WellNestedWordProblem.CubicalGeometry.RelativeBankActions
import WellNestedWordProblem.CubicalGeometry.TrivialFillingGeometry

/-! A clique in the dual of the pulled-back walls gives a
transverse family in the original bank. Every pair of flipped
halfspaces has four occupied sectors by its actual dual square. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
attribute [local instance] Electric.Combing.toGroup
set_option maxHeartbeats 3600000
noncomputable section

variable {G : Type} [GroupLaw G] {seeds : List (Set G)}
variable (disc : Discrete seeds) (K : Subgroup G) [K.Normal] (loops : CubicalOrbitLoops seeds disc K)
variable (geometry : FilledSquareGeometry disc K) (embed : CellsEmbedded seeds K)
local notation "Quo" => (G⧸K)
local notation "V" => (FilledOrbitVertex disc K)
local notation "E" => (FilledOrbitGerm disc K)
local notation "Bank" => (filledWallBank disc K loops)
local notation "Src" => (filledGermSource disc K)
local notation "Dst" => (filledGermTarget disc K)
local notation "Side" => (filledDirectedSide disc K loops)
local notation "Sector" => (filledSectorSide disc K loops)
local notation "J" => (filledBankGroup disc K loops)
local instance instMulActionQuotientSubgroupFilledOrbitVertex_wNCubeRelativeSeedRank : MulAction Quo V := filledOrbitGroupAction disc K

include geometry embed in
theorem filled_relative_seed_rank_lt (f : E) (o : Bank f) (d : ℕ)
    (ambient : ∀ A : Finset E,
      (∀ x∈A,∀ y∈A,x≠y→FilledCornerTouch disc K x y)→A.card≤d) :
    letI : GroupLaw (J f) := WNPlane.projectLaw _
    letI : Group (J f) := @Electric.Combing.toGroup (J f) (WNPlane.projectLaw _)
    ∀ {s : List (Set (J f))} (smallDisc : Discrete s),
      (∀ U∈orbits s,∃ e : E,Src e∈Bank f ∧ Dst e∈Bank f ∧
        ∀ g : J f,g∈U ↔ g.val • o.val∈Side e) →
      ∀ A : Finset (FilledOrbitGerm smallDisc (⊥ : Subgroup (J f))),
        (∀ x∈A,∀ y∈A,x≠y→FilledCornerTouch smallDisc ⊥ x y) → A.card<d := by
  classical
  let _ : GroupLaw (J f) := WNPlane.projectLaw _
  let _ : Group (J f) := @Electric.Combing.toGroup (J f) (WNPlane.projectLaw _)
  intro s smallDisc read A clique
  let U (i : A) := edgeWall i.val.out.edge
  have realized (i : A) := read (U i).val (U i).property
  choose q start finish readsSide using realized
  have hits (i : A) (b : Bool) (g : J f) :
      g∈(if b then (U i).val else (U i).valᶜ) ↔ g.val • o.val∈Sector (q i) b := by
    cases b
    · exact not_congr (readsSide i g)
    · exact readsSide i g
  have transverse (i j : A) (ne : i≠j) :
      filledWallsTransverseOn disc K loops (Bank f) (q i) (q j) := by
    have cross : WallCrosses (U i) (U j) :=
      trivial_filling_projected_corner_crosses smallDisc
        (clique i.val i.property j.val j.property (fun eq=>ne (Subtype.ext eq)))
    intro a b
    have both : ((if a then (U i).val else (U i).valᶜ) ∩
        (if b then (U j).val else (U j).valᶜ)).Nonempty := by
      cases a <;> cases b
      · exact cross.2.2.2
      · exact cross.2.2.1
      · exact cross.2.1
      · exact cross.1
    obtain ⟨g,atI,atJ⟩ := both
    exact ⟨g.val • o.val,filled_bank_group_moves_site disc K loops g o.property,
      (hits i a g).mp atI,(hits j b g).mp atJ⟩
  simpa only [Fintype.card_coe] using filled_transverse_family_in_bank_has_smaller_rank
    disc K loops geometry embed f d ambient q (fun i=>⟨start i,finish i⟩) transverse

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_relative_seed_rank_lt

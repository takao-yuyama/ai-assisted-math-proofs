import WellNestedWordProblem.CubicalGeometry.FilledWallConvexity

/-! The vertices on either side of a filled wall that are
incident to a crossing edge form a convex bank. Descending
squares slide a crossing edge along geodesics in that bank. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open SimpleGraph
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G : Type} [GroupLaw G] {seeds : List (Set G)} (disc : Discrete seeds) (K : Subgroup G)
variable (loops : CubicalOrbitLoops seeds disc K)

local notation "V" => (FilledOrbitVertex disc K)
local notation "H" => (filledOrbitGraph disc K loops)
local notation "Src" => (filledGermSource disc K)
local notation "Dst" => (filledGermTarget disc K)
local notation "Side" => (filledDirectedSide disc K loops)

def filledWallBank (f : FilledOrbitGerm disc K) : Set V :=
  {x | ∃ e : FilledOrbitGerm disc K,Src e=x ∧ Side e=Side f}

local notation "Bank" => (filledWallBank disc K loops)

theorem filled_wall_bank_in_side (f : FilledOrbitGerm disc K) : Bank f⊆Side f := by
  rintro x ⟨e,rfl,eq⟩
  exact eq ▸ filled_directed_side_has_source disc K loops e

variable (geometry : FilledSquareGeometry disc K) (embed : CellsEmbedded seeds K)
local notation "Level" => (filledDepth disc K geometry embed loops)

include geometry embed in
theorem filled_wall_bank_iff_has_crossing (f : FilledOrbitGerm disc K) (x : V) :
    x∈Bank f ↔ x∈Side f ∧ ∃ y,(H).Adj x y ∧ y∉Side f := by
  constructor
  · rintro ⟨e,rfl,eq⟩
    exact ⟨eq ▸ filled_directed_side_has_source disc K loops e,
      Dst e,filled_germ_is_adjacent disc K e,eq ▸ filled_directed_side_excludes_target disc K loops e⟩
  · rintro ⟨initial,y,adj,outside⟩
    obtain ⟨e,src,tip⟩ := filled_adjacency_has_germ disc K adj
    exact ⟨e,src,filled_crossing_germ_reads_same_side disc K loops geometry embed f e
      (src.symm ▸ initial) (tip.symm ▸ outside)⟩

include geometry embed in
theorem filled_wall_bank_moves_towards (f : FilledOrbitGerm disc K) {x u y : V}
    (xBank : x∈Bank f) (yBank : y∈Bank f) (uSide : u∈Side f)
    (adj : (H).Adj x u) (close : (H).dist u y+1=(H).dist x y) : u∈Bank f := by
  obtain ⟨e,rfl,eSide⟩ := xBank
  obtain ⟨g,rfl,gSide⟩ := yBank
  obtain ⟨r,rSrc,rDst⟩ := filled_adjacency_has_germ disc K adj
  have agree : Side e=Side g := eSide.trans gSide.symm
  have inside : Src e∈Side g := agree ▸ filled_directed_side_has_source disc K loops e
  have out : Dst e∉Side g := agree ▸ filled_directed_side_excludes_target disc K loops e
  have insideU : u∈Side g := gSide.symm ▸ uSide
  have ⟨upper,lower,_⟩ := filled_crossing_edge_lengths disc K loops inside out
  have atU := (filled_directed_side_distance disc K loops).mp insideU
  have toU : (H).dist (Src g) u+1=(H).dist (Src g) (Src e) := by
    simpa only [filled_graph_dist_comm disc K loops u (Src g),filled_graph_dist_comm disc K loops (Src e) (Src g)] using close
  have levelE : Level (Dst g) (Dst e)+1=Level (Dst g) (Src e) := by
    simp only [filled_depth_eq_distance,upper,lower]
  have levelR : Level (Dst g) (Dst r)+1=Level (Dst g) (Src e) := by
    simp only [filled_depth_eq_distance,rDst,←atU,lower,toU]
  have apart : Dst e≠Dst r := fun eq=>out ((eq.trans rDst).symm ▸ insideU)
  obtain ⟨p,q,square,_⟩ := filled_germs_have_descending_square disc K geometry embed loops (Dst g)
    rSrc.symm apart levelE levelR
  have src := (filled_square_source_tip_agreement disc K square).2.2.2.symm.trans rDst
  exact ⟨q,src,(filled_directed_side_of_opposite_edge disc K loops geometry embed square).symm.trans eSide⟩

include geometry embed in
theorem filled_wall_bank_convex (f : FilledOrbitGerm disc K) {x z y : V}
    (start : x∈Bank f) (finish : y∈Bank f)
    (on : (H).dist x z+(H).dist z y=(H).dist x y) : z∈Bank f := by
  have byDist (n : ℕ) (x : V) (distZ : (H).dist x z=n) (start : x∈Bank f)
      (on : (H).dist x z+(H).dist z y=(H).dist x y) : z∈Bank f := by
    induction n using Nat.strong_induction_on generalizing x with
    | h n ih =>
      by_cases equal : x=z
      · exact equal ▸ start
      · obtain ⟨u,near,le⟩ := filled_first_step_towards disc K loops geometry embed equal
        have ⟨tail,shorter⟩ := filled_tail_of_shortest_route disc K loops near le on
        have sits : (H).dist x u+(H).dist u y=(H).dist x y := by
          rw [SimpleGraph.dist_eq_one_iff_adj.mpr near,Nat.add_comm]
          exact shorter
        have side_U := filled_directed_side_convex disc K loops geometry embed f
          (filled_wall_bank_in_side disc K loops f start) (filled_wall_bank_in_side disc K loops f finish) sits
        have uIn := filled_wall_bank_moves_towards disc K loops geometry embed f start finish side_U near shorter
        exact ih ((H).dist u z) (by omega) u rfl uIn tail
  exact byDist ((H).dist x z) x rfl start on

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_wall_bank_convex

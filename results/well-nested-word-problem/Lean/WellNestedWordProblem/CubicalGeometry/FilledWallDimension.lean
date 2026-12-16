import WellNestedWordProblem.CubicalGeometry.FilledWallBanks

/-! At a bank vertex the transverse wall germ extends every
clique of directions tangent to that bank. In particular the
bank has strictly smaller cubical dimension. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open SimpleGraph
attribute [local instance] Electric.Combing.toGroup
open scoped Classical
noncomputable section

variable {G : Type} [GroupLaw G] {seeds : List (Set G)} (disc : Discrete seeds) (K : Subgroup G)

def FilledCornerTouch (e f : FilledOrbitGerm disc K) : Prop :=
  ∃ p q,FilledSquare disc K e p f q

theorem filled_corner_touch_symmetric {e f : FilledOrbitGerm disc K} (touch : FilledCornerTouch disc K e f) :
    FilledCornerTouch disc K f e := by
  obtain ⟨p,q,square⟩ := touch
  exact ⟨q,p,filled_square_swap_paths disc K square⟩

variable (loops : CubicalOrbitLoops seeds disc K)
variable (geometry : FilledSquareGeometry disc K) (embed : CellsEmbedded seeds K)

local notation "H" => (filledOrbitGraph disc K loops)
local notation "Src" => (filledGermSource disc K)
local notation "Dst" => (filledGermTarget disc K)
local notation "Side" => (filledDirectedSide disc K loops)
local notation "Bank" => (filledWallBank disc K loops)

include geometry embed in
theorem filled_bank_direction_touches_crossing_germ
    {e f : FilledOrbitGerm disc K} (base : Src e=Src f) (inBank : Dst f∈Bank e) :
    FilledCornerTouch disc K e f := by
  obtain ⟨g,where_,sameSide⟩ := inBank
  have eStart : Src e∈Side g := sameSide.symm ▸ filled_directed_side_has_source disc K loops e
  have eFinish : Dst e∉Side g := sameSide.symm ▸ filled_directed_side_excludes_target disc K loops e
  have ⟨distBoth,_,_⟩ := filled_crossing_edge_lengths disc K loops eStart eFinish
  have firstEq : (H).dist (Src g) (Src e)=1 := by
    rw [where_,base]
    exact SimpleGraph.dist_eq_one_iff_adj.mpr
      (show (H).Adj (Src f) (Dst f) from filled_germ_is_adjacent disc K f).symm
  have secondEq : (H).dist (Dst e) (Dst g)=1 :=
    (filled_graph_dist_comm disc K loops _ _).trans (distBoth.trans firstEq)
  obtain ⟨p,pStart,pFinish⟩ := filled_adjacency_has_germ disc K (SimpleGraph.dist_eq_one_iff_adj.mp secondEq)
  have notSame₁ : Dst e≠Dst f := by
    intro eq
    have atG := eq.trans where_.symm
    rw [atG] at eFinish
    exact eFinish (filled_directed_side_has_source disc K loops g)
  have notSame₂ : Src e≠Dst p := by
    intro eq
    exact filled_directed_side_excludes_target disc K loops g (eq.trans pFinish ▸ eStart)
  exact ⟨p,g,filled_four_cycle_is_square disc K geometry embed loops base (pFinish) pStart.symm where_.symm
    notSame₁ notSame₂⟩

include geometry embed in
theorem filled_bank_clique_extends_transversely
    {e : FilledOrbitGerm disc K} (S : Finset (FilledOrbitGerm disc K))
    (tangent : ∀ s∈S,Src s=Src e ∧ Dst s∈Bank e)
    (clique : ∀ x∈S,∀ y∈S,x≠y → FilledCornerTouch disc K x y) :
    e∉S ∧ ∀ x∈insert e S,∀ y∈insert e S,x≠y → FilledCornerTouch disc K x y := by
  have out : e∉S := fun h=>filled_directed_side_excludes_target disc K loops e
    (filled_wall_bank_in_side disc K loops e ((tangent _ h).2))
  refine ⟨out,?_⟩
  intro x hx y hy different
  rcases Finset.mem_insert.mp hx with rfl|oldX
  · have yInside : y∈S := (Finset.mem_insert.mp hy).resolve_left (fun same=>different same.symm)
    exact filled_bank_direction_touches_crossing_germ disc K loops geometry embed
      (tangent _ yInside).1.symm (tangent _ yInside).2
  · rcases Finset.mem_insert.mp hy with rfl|oldY
    · exact filled_corner_touch_symmetric disc K
        (filled_bank_direction_touches_crossing_germ disc K loops geometry embed (tangent _ oldX).1.symm (tangent _ oldX).2)
    · exact clique x oldX y oldY different

include geometry embed in
theorem filled_bank_clique_has_smaller_rank
    (d : ℕ)
    (ambient : ∀ (A : Finset (FilledOrbitGerm disc K)),
      (∀ x∈A,∀ y∈A,x≠y → FilledCornerTouch disc K x y) → A.card≤d)
    {e : FilledOrbitGerm disc K} (S : Finset (FilledOrbitGerm disc K))
    (tangent : ∀ s∈S,Src s=Src e ∧ Dst s∈Bank e)
    (clique : ∀ x∈S,∀ y∈S,x≠y → FilledCornerTouch disc K x y) : S.card<d := by
  obtain ⟨out,extended⟩ := filled_bank_clique_extends_transversely disc K loops geometry embed S tangent clique
  have size := ambient (insert e S) extended
  rw [Finset.card_insert_of_notMem out] at size
  exact size

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_bank_clique_has_smaller_rank

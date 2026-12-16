import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinSingleHorizontalCrossing

/-! A single spacing requirement on physical wall origins gives
both the arbitrarily long turns used for linear separation and
the collar no-backtracking hypothesis, with the same tracking
radius selected before refining the voltage. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
open WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex
noncomputable section

variable {L V I : Type} {E : L→L→Prop} {X : Local E V} {o : V}
variable [Finite V] {δ M κ H : ℕ}

variable (C : I→Set (sites X o)) (active : (a : L)→I→Index E a→Prop)
variable (ir : ∀ a,¬ E a a)
variable (convex : ∀ i,Convex (metric X o) (C i))
variable (overlap : ∀ {i j},i≠j → OverlapBound (metric X o) (C i) (C j) (4*δ) M)
variable (wide : WallOriginsSeparate X o (collarTurnThreshold δ (2*δ+1) M+2))

local notation "S" => (fun a=>selectedArtinCollarWallGeometry (ir a) δ M C (active a) convex overlap wide)

theorem selected_artin_turns_are_long_of_spacing
    (far : WallOriginsSeparate X o (H+2)) :
    RichCollarTurns C active S H := by
  intro a b c t ne ha hb x hx y hy
  exact artin_selected_bank_distances_of_wide_origins (ir a) H C (fun i=>selectedTurnCuts (active a i))
    (active a) (fun i u d read pick=>(selected_turn_cut_of_edge (active a i) d u).mpr ⟨read,pick⟩)
    far ne ha hb x hx y hy

theorem selected_artin_collar_no_backtracking_of_spacing
    (hyp : Rips.FourPoint (metric X o) δ) (track : CollarRouteTracking (metric X o) δ M κ)
    (Q : ℕ) (gap : Q < H) (far : WallOriginsSeparate X o (H+2))
    (separate : ∀ {i j},i≠j → OverlapBound (metric X o) (C i) (C j) (2*κ) Q) :
    ∀ a i,(S a).NoBacktrackingAt i := by
  intro a i b c same ne ⟨x,hx⟩ ⟨y,hy⟩
  have tall := selected_artin_turns_are_long_of_spacing C active ir convex overlap wide far
  apply (S a).no_backtracking_of_tracked_routes hyp (geodesic X o) track i Q
    (fun j diff=>?_) (convex i)
    (fun _ _ _ neq ha hb u hu v hv=>gap.trans_le (tall a neq ha hb u hu v hv))
    same ne x hx y hy
  intro u hu v hv
  have enlarge (C : Set (sites X o)) (z : sites X o)
      (touch : z∈Superconvex.neighborhood (metric X o) C κ) : z∈Superconvex.neighborhood (metric X o) C (2*κ) := by
    obtain ⟨w,hit,near⟩ := touch
    exact ⟨w,hit,near.trans (by omega)⟩
  exact separate diff u ⟨enlarge _ _ hu.1,enlarge _ _ hu.2⟩ v ⟨enlarge _ _ hv.1,enlarge _ _ hv.2⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.selected_artin_collar_no_backtracking_of_spacing

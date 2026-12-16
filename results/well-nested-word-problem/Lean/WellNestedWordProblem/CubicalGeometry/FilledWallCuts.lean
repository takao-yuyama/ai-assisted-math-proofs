import WellNestedWordProblem.CubicalGeometry.FilledSquareMetrics

/-! An edge determines an oriented wall by comparing distances
to its two endpoints. A second edge crossing this wall reads
the very same cut, by sliding it along descending squares. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open SimpleGraph
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G : Type} [GroupLaw G] {seeds : List (Set G)} (disc : Discrete seeds) (K : Subgroup G)
variable (loops : CubicalOrbitLoops seeds disc K)

local notation "H" => (filledOrbitGraph disc K loops)
local notation "Src" => (filledGermSource disc K)
local notation "Dst" => (filledGermTarget disc K)
local notation "Rev" => (reverseFilledGerm disc K)

theorem filled_graph_dist_comm (x y : FilledOrbitVertex disc K) :
    (H).dist x y=(H).dist y x := SimpleGraph.dist_comm

def filledDirectedSide (e : FilledOrbitGerm disc K) : Set (FilledOrbitVertex disc K) :=
  {x | (H).dist x (Src e)<(H).dist x (Dst e)}

local notation "Side" => (filledDirectedSide disc K loops)

theorem filled_directed_side_distance {e : FilledOrbitGerm disc K} {x : FilledOrbitVertex disc K} :
    x∈Side e ↔ (H).dist (Src e) x+1=(H).dist (Dst e) x := by
  have jump := filled_orbit_adjacent_distances disc K loops x (filled_germ_is_adjacent disc K e)
  change (H).dist x (Src e)<(H).dist x (Dst e) ↔ _
  rw [filled_graph_dist_comm disc K loops (Src e) x,filled_graph_dist_comm disc K loops (Dst e) x]
  dsimp only at jump
  omega

theorem filled_other_side_distance {e : FilledOrbitGerm disc K} {x : FilledOrbitVertex disc K} :
    x∉Side e ↔ (H).dist (Dst e) x+1=(H).dist (Src e) x := by
  have jump := filled_orbit_adjacent_distances disc K loops x (filled_germ_is_adjacent disc K e)
  change ¬(H).dist x (Src e)<(H).dist x (Dst e) ↔ _
  rw [filled_graph_dist_comm disc K loops (Src e) x,filled_graph_dist_comm disc K loops (Dst e) x]
  dsimp only at jump
  omega

theorem filled_reverse_directed_side (e : FilledOrbitGerm disc K) : Side (Rev e)=(Side e)ᶜ := by
  ext x
  change (x∈Side (Rev e)) ↔ x∉Side e
  rw [filled_directed_side_distance,filled_other_side_distance,filled_germ_reverse_source,filled_germ_reverse_target]

theorem filled_directed_side_has_source (e : FilledOrbitGerm disc K) : Src e∈Side e := by
  have d : (H).dist (Dst e) (Src e)=1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr (show (H).Adj (Src e) (Dst e) from filled_germ_is_adjacent disc K e).symm
  exact (filled_directed_side_distance disc K loops).mpr (by rw [d,SimpleGraph.dist_self])

theorem filled_directed_side_excludes_target (e : FilledOrbitGerm disc K) : Dst e∉Side e := by
  have d : (H).dist (Src e) (Dst e)=1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr (filled_germ_is_adjacent disc K e)
  exact (filled_other_side_distance disc K loops).mpr (by rw [d,SimpleGraph.dist_self])

variable (geometry : FilledSquareGeometry disc K) (embed : CellsEmbedded seeds K)

include geometry embed in
theorem filled_directed_side_of_opposite_edge {e f g h : FilledOrbitGerm disc K}
    (sq : FilledSquare disc K e f g h) : Side e=Side h :=
  Set.ext (fun o=>filled_square_opposite_edge_distance_comparison disc K geometry embed loops o sq)

theorem filled_crossing_edge_lengths {e f : FilledOrbitGerm disc K}
    (start : Src e∈Side f) (finish : Dst e∉Side f) :
    let n := (H).dist (Src f) (Src e)
    (H).dist (Dst f) (Dst e)=n ∧ (H).dist (Dst f) (Src e)=n+1 ∧ (H).dist (Src f) (Dst e)=n+1 := by
  have x := (filled_directed_side_distance disc K loops).mp start
  have y := (filled_other_side_distance disc K loops).mp finish
  have a := filled_orbit_adjacent_distances disc K loops (Src f) (filled_germ_is_adjacent disc K e)
  have b := filled_orbit_adjacent_distances disc K loops (Dst f) (filled_germ_is_adjacent disc K e)
  dsimp only at a b ⊢
  exact ⟨by omega,by omega,by omega⟩

include geometry embed in
/-- Every edge crossing the given cut, with the same orientation,
can be joined to its defining edge by a sequence of opposite faces. -/
theorem filled_crossing_germ_reads_same_side (f : FilledOrbitGerm disc K) (e : FilledOrbitGerm disc K)
    (start : Src e∈Side f) (finish : Dst e∉Side f) : Side e=Side f := by
  let a := Src f
  let b := Dst f
  have connected := filled_orbit_graph_connected disc K loops
  have step (n : ℕ) (e : FilledOrbitGerm disc K) (depth : (H).dist a (Src e)=n)
      (start : Src e∈Side f) (finish : Dst e∉Side f) : Side e=Side f := by
    induction n using Nat.strong_induction_on generalizing e with
    | h n ih =>
      have ⟨bv,bu,av⟩ := filled_crossing_edge_lengths disc K loops start finish
      change (H).dist b (Dst e)=(H).dist a (Src e) at bv
      change (H).dist b (Src e)=(H).dist a (Src e)+1 at bu
      change (H).dist a (Dst e)=(H).dist a (Src e)+1 at av
      rw [depth] at bv bu av
      by_cases zero : n=0
      · have eqA : Src e=a := ((connected a (Src e)).dist_eq_zero_iff.mp (depth.trans zero)).symm
        have eqB : Dst e=b := ((connected b (Dst e)).dist_eq_zero_iff.mp (bv.trans zero)).symm
        rw [filled_germs_same_endpoints disc K geometry embed loops (e:=e) (f:=f) eqA eqB]
      · have notBase : filledDepth disc K geometry embed loops a (Src e)≠0 := by
          rw [filled_depth_eq_distance,depth]
          exact zero
        obtain ⟨u,adj,lo⟩ := filled_depth_descends disc K geometry embed loops a (Src e) notBase
        simp only [filled_depth_eq_distance] at lo
        rw [depth] at lo
        obtain ⟨r,rSrc,rDst⟩ := filled_adjacency_has_germ disc K adj.symm
        have adjacentB := filled_orbit_adjacent_distances disc K loops b adj
        have compareU := filled_orbit_adjacent_distances disc K loops u (filled_germ_is_adjacent disc K f)
        dsimp only at adjacentB compareU
        rw [filled_graph_dist_comm disc K loops u a,filled_graph_dist_comm disc K loops u b] at compareU
        have atU : (H).dist b u=n := by
          change (H).dist a u+1=(H).dist b u ∨ (H).dist b u+1=(H).dist a u at compareU
          rw [bu] at adjacentB
          omega
        have different : Dst e≠Dst r := by
          intro eq
          have same := congrArg ((H).dist a) (eq.trans rDst)
          rw [av] at same
          omega
        have eLower : filledDepth disc K geometry embed loops b (Dst e)+1=filledDepth disc K geometry embed loops b (Src e) := by
          simp only [filled_depth_eq_distance,bv,bu]
        have rLower : filledDepth disc K geometry embed loops b (Dst r)+1=filledDepth disc K geometry embed loops b (Src e) := by
          simp only [filled_depth_eq_distance,rDst,atU,bu]
        obtain ⟨p,q,square,drop⟩ := filled_germs_have_descending_square disc K geometry embed loops b
          rSrc.symm different eLower rLower
        have match_ := filled_square_source_tip_agreement disc K square
        have less : (H).dist b (Dst q)+1=n := by
          simpa only [filled_depth_eq_distance,match_.2.1,bv] using drop
        have aQ₁ := filled_orbit_adjacent_distances disc K loops a (filled_germ_is_adjacent disc K p)
        have aQ₂ := filled_orbit_adjacent_distances disc K loops a (filled_germ_is_adjacent disc K q)
        dsimp only at aQ₁ aQ₂
        rw [←match_.2.2.1,match_.2.1,av] at aQ₁
        rw [←match_.2.2.2,rDst] at aQ₂
        have atQ : (H).dist a (Dst q)=n := by omega
        have inQ : Src q∈Side f := by
          apply (filled_directed_side_distance disc K loops).mpr
          change (H).dist a (Src q)+1=(H).dist b (Src q)
          rw [←match_.2.2.2,rDst,atU,lo]
        have outQ : Dst q∉Side f := (filled_other_side_distance disc K loops).mpr (less.trans atQ.symm)
        have eq : Side q=Side f := ih ((H).dist a (Src q)) (by rw [←match_.2.2.2,rDst];omega) q rfl inQ outQ
        exact (filled_directed_side_of_opposite_edge disc K loops geometry embed square).trans eq
  exact step ((H).dist a (Src e)) e rfl start finish

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_crossing_germ_reads_same_side

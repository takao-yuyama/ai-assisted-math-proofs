import WellNestedWordProblem.CubicalGeometry.FilledBoundaryColorPreservation
import WellNestedWordProblem.CubicalGeometry.FilledBankCutGraph

/-! A developed boundary is exactly the connected component of the
reference wall bank cut along the lower colours. A partial sheet state
has to supply lifts for all edges above the current gluing colour. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.CubicalGeometry.SquarePaths WellNestedWordProblem.CubicalGeometry.WallColoring WellNestedWordProblem.Geometry.TriangleCore Relation SimpleGraph
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G U : Type} [GroupLaw G] {seeds : List (Set G)}
variable (disc : Discrete seeds) (K : Subgroup G) (loops : CubicalOrbitLoops seeds disc K)
variable (geometry : FilledSquareGeometry disc K) (embed : CellsEmbedded seeds K)
variable {B : Graded (FilledOrbitVertex disc K)} (P : PartialChamberSheets B U)

local notation "V" => (FilledOrbitVertex disc K)
local notation "H" => (filledOrbitGraph disc K loops)
local notation "Bank" => (filledWallBank disc K loops)
local notation "W" => (FilledWall disc K loops)
local notation "Wall" => (filledWallOfGerm disc K loops)
local notation "Src" => (filledGermSource disc K)
local notation "Dst" => (filledGermTarget disc K)
local notation "Missing" => (filledBankCrossingMissing disc K loops P)

include geometry embed in
theorem developed_filled_boundary_is_cut_component
    (edges : B.edge=(H).Adj) (r k : ℕ) {Z : Type} (label : W→Z) (N : Z→Finset Z)
    (near : ∀ a b,(filledWallProximity disc K loops r).Adj a b → label b∈N (label a))
    (paint : (V × U)→Z→Fin (k+1)) (j : Fin (k+1))
    (proper : ∀ x a b,b∈N a → paint x a≠paint x b)
    (higher : ∀ {x y},P.liftedEdge x y → ∀ e : FilledOrbitGerm disc K,
      Src e=x.1 → Dst e=y.1 → j<paint x (label (Wall e)))
    (matched : ∀ {x y},P.liftedEdge x y → ∀ e : FilledOrbitGerm disc K,
      Src e=x.1 → Dst e=y.1 → Same N (k+1) (paint x) (paint y) (label (Wall e)))
    (totalHigher : ∀ (z : V × U) (e : FilledOrbitGerm disc K),Src e=z.1 →
      j<paint z (label (Wall e)) → ∃ u : U,P.liftedEdge z (Dst e,u))
    {x : V × U} {f : FilledOrbitGerm disc K} (start : Missing f x)
    (colourX : paint x (label (Wall f))=j) :
    let cut := filledBankCutGraph disc K loops f (fun w=>j<paint x (label w))
    ∀ v : Bank f,
      cut.Reachable ⟨x.1,missing_filled_bank_crossing_is_in_bank disc K loops P start⟩ v ↔
      ∃ u : U,ReflTransGen P.liftedEdge x (v.val,u) ∧ Missing f (v.val,u) := by
  classical
  intro cut v
  let base : Bank f := ⟨x.1,missing_filled_bank_crossing_is_in_bank disc K loops P start⟩
  have same_above {z : V × U} (reached : ReflTransGen P.liftedEdge x z) (boundary : Missing f z)
      {e : FilledOrbitGerm disc K} (s : Src e∈Bank f) (t : Dst e∈Bank f) :
      j<paint x (label (Wall e)) ↔ j<paint z (label (Wall e)) := by
    have close := near _ _ (filled_tangent_edge_wall_near disc K loops r s t)
    have reduced := filled_boundary_label_type_preserved disc K loops geometry embed P edges r k label N
      near paint j higher matched reached start boundary colourX
    have full := (CubicalGeometry.WallColoring.same_stabilizes_at_color_rank N k (paint x) (paint z) (label (Wall f))
      (by rw [colourX]; exact Nat.le_of_lt_succ j.isLt)).mp reduced
    have colourZ := (full.color N).symm.trans colourX
    have eq := higher_color_iff_of_same_boundary_type N k (paint x) (paint z)
      (label (Wall f)) (label (Wall e)) close full (proper x _ _ close) (proper z _ _ close)
    simpa only [colourX,colourZ] using eq
  constructor
  · intro reached
    have extend {a b : Bank f} (route : cut.Walk a b) :
        ∀ u : U,ReflTransGen P.liftedEdge x (a.val,u) → Missing f (a.val,u) →
          ∃ u : U,ReflTransGen P.liftedEdge x (b.val,u) ∧ Missing f (b.val,u) := by
      induction route with
      | nil => exact fun u go miss => ⟨u,go,miss⟩
      | @cons a b c step _ ih =>
        intro u go miss
        obtain ⟨e,here,there,high⟩ := step
        have valid := (same_above go miss (here.symm ▸ a.property) (there.symm ▸ b.property)).mp high
        obtain ⟨v,lift⟩ := totalHigher (a.val,u) e here valid
        have across : P.liftedEdge (a.val,u) (b.val,v) := there ▸ lift
        have next := missing_filled_bank_crossing_moves disc K loops P edges across b.property miss
        exact ih v (go.tail across) next
    exact extend reached.some x.2 (by change ReflTransGen P.liftedEdge x (x.1,x.2); rw [Prod.mk.eta])
      (by simpa only [Prod.mk.eta] using start)
  · rintro ⟨u,go,miss⟩
    obtain ⟨p,_,_,loc,read,lifts,first,last⟩ :=
      lift_arc_in_filled_boundary disc K loops geometry embed P edges go start miss
    let site (i : ℕ) (hi : i≤p.n) : Bank f :=
      ⟨(loc i).1,missing_filled_bank_crossing_is_in_bank disc K loops P (read i hi).2.2⟩
    have carries (i : ℕ) (hi : i≤p.n) : cut.Reachable base (site i hi) := by
      induction i with
      | zero =>
        have identity : site 0 hi=base := Subtype.ext (congrArg Prod.fst first)
        exact identity.symm ▸ Reachable.rfl
      | succ i ih =>
        have previous : i≤p.n := by omega
        have lift := lifts i hi
        obtain ⟨e,s,t⟩ := filled_adjacency_has_germ disc K (edges ▸ lift.1)
        have sourceBank : (loc i).1∈Bank f := (site i previous).property
        have targetBank : (loc (i+1)).1∈Bank f := (site (i+1) hi).property
        have match_ := same_above (read i previous).2.1 (read i previous).2.2
          (s.symm ▸ sourceBank) (t.symm ▸ targetBank)
        have crosses : cut.Adj (site i previous) (site (i+1) hi) :=
          ⟨e,s,t,match_.mpr (higher lift e s t)⟩
        exact (ih previous).trans crosses.reachable
    have identity : site p.n le_rfl=v := Subtype.ext (congrArg Prod.fst last)
    exact identity ▸ carries p.n le_rfl

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.developed_filled_boundary_is_cut_component

import WellNestedWordProblem.CubicalGeometry.PartialBoundaryHalfspaces
import WellNestedWordProblem.CubicalGeometry.LiftedChamberGeodesics
import WellNestedWordProblem.CubicalGeometry.FilledWallProximity
import WellNestedWordProblem.CubicalGeometry.WallColorCorridors

/-! The shortest path between two nearby walls in a developed
chamber lifts to a gallery of glued edges. Every crossed wall
is close to the final boundary wall, so its lower colour
propagates along the gallery. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.CubicalGeometry.SquarePaths WellNestedWordProblem.CubicalGeometry.WallColoring WellNestedWordProblem.Geometry.TriangleCore Relation
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G U : Type} [GroupLaw G] {seeds : List (Set G)} (disc : Discrete seeds) (K : Subgroup G)
variable (loops : CubicalOrbitLoops seeds disc K)

local notation "H" => (filledOrbitGraph disc K loops)
local notation "Src" => (filledGermSource disc K)
local notation "Dst" => (filledGermTarget disc K)
local notation "Side" => (filledDirectedSide disc K loops)
local notation "W" => (FilledWall disc K loops)
local notation "Wall" => (filledWallOfGerm disc K loops)
local notation "Support" => (filledWallSupport disc K loops)
local notation "D" => (filledMetric disc K loops)

variable {B : Graded (FilledOrbitVertex disc K)} (P : PartialChamberSheets B U)

theorem missing_filled_bank_crossing_has_support
    {f : FilledOrbitGerm disc K} {x : FilledOrbitVertex disc K × U}
    (miss : filledBankCrossingMissing disc K loops P f x) : x.1∈Support (Wall f) := by
  obtain ⟨e,atX,side,_⟩ := miss
  exact (filled_wall_support_has_crossing_germ disc K loops _ _).mpr
    ⟨e,atX,congrArg (unorientedFilledWall disc K loops) (Subtype.ext side)⟩

variable (geometry : FilledSquareGeometry disc K) (embed : CellsEmbedded seeds K)

include geometry embed in
theorem different_filled_boundary_walls_with_same_label_color_are_far
    (edges : B.edge=(H).Adj) (r k : ℕ) {Z : Type} (label : W→Z) (N : Z→Finset Z) {n : ℕ}
    (near : ∀ a b,(filledWallProximity disc K loops r).Adj a b → label b∈N (label a))
    (paint : (FilledOrbitVertex disc K × U)→Z→Fin n) (j : Fin n)
    (proper : ∀ x a b,b∈N a → paint x a≠paint x b)
    (higher : ∀ {x y},P.liftedEdge x y → ∀ e : FilledOrbitGerm disc K,
      Src e=x.1 → Dst e=y.1 → j<paint x (label (Wall e)))
    (matched : ∀ {x y},P.liftedEdge x y → ∀ e : FilledOrbitGerm disc K,
      Src e=x.1 → Dst e=y.1 → Same N (k+1) (paint x) (paint y) (label (Wall e)))
    {x y : FilledOrbitVertex disc K × U} (reach : ReflTransGen P.liftedEdge x y)
    {e f : FilledOrbitGerm disc K}
    (left : filledBankCrossingMissing disc K loops P e x) (right : filledBankCrossingMissing disc K loops P f y)
    (different : Wall e≠Wall f) (colourX : paint x (label (Wall e))=j) (colourY : paint y (label (Wall f))=j) :
    r<(D).d x.1 y.1 := by
  by_contra! small
  have xSupport := missing_filled_bank_crossing_has_support disc K loops P left
  have ySupport := missing_filled_bank_crossing_has_support disc K loops P right
  have neighbors : label (Wall f)∈N (label (Wall e)) := near _ _ ⟨different,x.1,xSupport,y.1,ySupport,small⟩
  let C := {v : FilledOrbitVertex disc K | ∃ s : U,ReflTransGen P.liftedEdge y (v,s)}
  have fromY : ReflTransGen P.liftedEdge y x := P.reverse_lifted_path reach
  have atX : x.1∈C := ⟨x.2,by simpa only [Prod.mk.eta] using fromY⟩
  have atY : y.1∈C := ⟨y.2,by rw [Prod.mk.eta]⟩
  have convex := filled_partial_chamber_components_convex disc K loops geometry embed P edges y
  have center (v : FilledOrbitVertex disc K) : ∃ B' : Graded (FilledOrbitVertex disc K),
      B'.edge=B.edge ∧ B'.level v=0 :=
    ⟨filledGrading disc K geometry embed loops v,edges.symm,filled_depth_at_root disc K geometry embed loops v⟩
  obtain ⟨p,first,last,len⟩ := filled_metric_geodesic disc K loops x.1 y.1
  have inChamber (i : ℕ) (hi : i≤p.n) : p.v i∈C := by
    have onPath : (D).d x.1 (p.v i)+(D).d (p.v i) y.1=(D).d x.1 y.1 := by
      rw [←first,←last,p.from_first i hi,p.to_last i hi,p.endpoints]
      omega
    exact convex _ atX _ atY _ onPath
  have edgeOfDist (u v : FilledOrbitVertex disc K) : B.edge u v ↔ (D).d u v=1 := by
    rw [edges]
    exact SimpleGraph.dist_eq_one_iff_adj.symm
  obtain ⟨site,read,lifts,start,finish⟩ := P.lift_arc_in_component edgeOfDist center y p first last fromY
    .refl inChamber
  have crosses (i : ℕ) : ∃ a : FilledOrbitGerm disc K,
      i<p.n → P.liftedEdge (site i) (site (i+1)) ∧ Src a=(site i).1 ∧ Dst a=(site (i+1)).1 := by
    by_cases hi : i<p.n
    · have step := lifts i hi
      obtain ⟨a,s,t⟩ := filled_adjacency_has_germ disc K (edges ▸ step.1)
      exact ⟨a,fun _=>⟨step,s,t⟩⟩
    · exact ⟨f,fun lt=>(hi lt).elim⟩
  choose crossed cross using crosses
  have nearLast (i : ℕ) (hi : i<p.n) : label (Wall f)∈N (label (Wall (crossed i))) := by
    obtain ⟨lift,source,target⟩ := cross i hi
    have separate : Wall (crossed i)≠Wall f := fun eq=>
      partial_boundary_wall_has_no_lifted_crossing disc K loops geometry embed P edges right
        (read i hi.le).2 lift source target eq
    have one : (site i).1∈Support (Wall (crossed i)) :=
      (filled_wall_support_has_crossing_germ disc K loops _ _).mpr ⟨crossed i,source,rfl⟩
    have distance : (D).d (site i).1 y.1≤r := by
      rw [(read i hi.le).1,←last,p.to_last i hi.le,len]
      omega
    exact near _ _ ⟨separate,(site i).1,one,y.1,ySupport,distance⟩
  exact corridor N k p.n (fun i=>paint (site i)) (fun i=>label (Wall (crossed i))) (label (Wall e)) (label (Wall f)) j
    (proper (site 0)) neighbors nearLast
    (fun i hi=>higher (cross i hi).1 (crossed i) (cross i hi).2.1 (cross i hi).2.2)
    (fun i hi=>matched (cross i hi).1 (crossed i) (cross i hi).2.1 (cross i hi).2.2)
    (start.symm ▸ colourX) (finish.symm ▸ colourY)

include geometry embed in
theorem different_filled_boundary_walls_with_same_color_are_far
    (edges : B.edge=(H).Adj) (r k : ℕ) (N : W→Finset W) {n : ℕ}
    (near : ∀ a b,(filledWallProximity disc K loops r).Adj a b → b∈N a)
    (paint : (FilledOrbitVertex disc K × U)→W→Fin n) (j : Fin n)
    (proper : ∀ x a b,b∈N a → paint x a≠paint x b)
    (higher : ∀ {x y},P.liftedEdge x y → ∀ e : FilledOrbitGerm disc K,
      Src e=x.1 → Dst e=y.1 → j<paint x (Wall e))
    (matched : ∀ {x y},P.liftedEdge x y → ∀ e : FilledOrbitGerm disc K,
      Src e=x.1 → Dst e=y.1 → Same N (k+1) (paint x) (paint y) (Wall e))
    {x y : FilledOrbitVertex disc K × U} (reach : ReflTransGen P.liftedEdge x y)
    {e f : FilledOrbitGerm disc K}
    (left : filledBankCrossingMissing disc K loops P e x) (right : filledBankCrossingMissing disc K loops P f y)
    (different : Wall e≠Wall f) (colourX : paint x (Wall e)=j) (colourY : paint y (Wall f)=j) :
    r<(D).d x.1 y.1 :=
  different_filled_boundary_walls_with_same_label_color_are_far disc K loops P geometry embed
    edges r k id N near paint j proper higher matched reach left right different colourX colourY

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.different_filled_boundary_walls_with_same_label_color_are_far

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.different_filled_boundary_walls_with_same_color_are_far

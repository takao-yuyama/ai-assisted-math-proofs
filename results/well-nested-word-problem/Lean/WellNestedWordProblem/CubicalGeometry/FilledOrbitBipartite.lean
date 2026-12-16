import WellNestedWordProblem.CubicalGeometry.OrbitSheetRepresentation
import Mathlib.Data.ZMod.Basic

/-! Projected actual square boundaries and edge identifications
preserve length parity. The filled orbit graph therefore has a
bipartition even before establishing its median geometry. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.CubicalGeometry.SquarePaths
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G : Type} [GroupLaw G] {seeds : List (Set G)}

abbrev FilledOrbitVertex (disc : Discrete seeds) (K : Subgroup G) :=
  letI := vertexAction disc
  Quotient (MulAction.orbitRel K (Vertices seeds))

def filledVertex (disc : Discrete seeds) (K : Subgroup G) (x : Vertices seeds) : FilledOrbitVertex disc K :=
  letI := vertexAction disc
  Quotient.mk (MulAction.orbitRel K (Vertices seeds)) x

private def unitReading (_ _ : Vertices seeds) : Multiplicative (ZMod 2) :=
  Multiplicative.ofAdd 1

private theorem unit_reading_closed : Closed (principalGrading seeds) unitReading where
  inverse := by
    intro x y h
    change Multiplicative.ofAdd (1 : ZMod 2)=(Multiplicative.ofAdd (1 : ZMod 2))⁻¹
    exact congrArg Multiplicative.ofAdd (show (1 : ZMod 2) = -1 by decide)
  square := fun _ _ _ _ _ _=>rfl

def filledVertexParity (disc : Discrete seeds) (K : Subgroup G) (loops : CubicalOrbitLoops seeds disc K) :
    FilledOrbitVertex disc K→ZMod 2 := by
  let _ := vertexAction disc
  refine Quotient.lift (fun x=>Multiplicative.toAdd (potential (principalGrading seeds) unitReading x)) ?_
  rintro x y ⟨k,read⟩
  have invariant := cubical_orbit_sheet_potential disc K loops unitReading unit_reading_closed
    (fun _ {_ _} _=>rfl) k y
  exact congrArg Multiplicative.toAdd (read ▸ invariant)

theorem filled_vertex_parity_flips (disc : Discrete seeds) (K : Subgroup G) (loops : CubicalOrbitLoops seeds disc K)
    {x y : Vertices seeds} (edge : (dualGraph seeds).Adj x.val y.val) :
    filledVertexParity disc K loops (filledVertex disc K y)=
      filledVertexParity disc K loops (filledVertex disc K x)+1 := by
  have read := integrate (principalGrading seeds) unitReading unit_reading_closed edge
  exact congrArg Multiplicative.toAdd read.symm

def FilledOrbitAdj (disc : Discrete seeds) (K : Subgroup G) (u v : FilledOrbitVertex disc K) : Prop :=
  ∃ x y : Vertices seeds,(dualGraph seeds).Adj x.val y.val ∧ filledVertex disc K x=u ∧ filledVertex disc K y=v

theorem filled_orbit_adj_parity_flips (disc : Discrete seeds) (K : Subgroup G)
    (loops : CubicalOrbitLoops seeds disc K) {u v : FilledOrbitVertex disc K} (edge : FilledOrbitAdj disc K u v) :
    filledVertexParity disc K loops v=filledVertexParity disc K loops u+1 := by
  obtain ⟨x,y,adj,rfl,rfl⟩ := edge
  exact filled_vertex_parity_flips disc K loops adj

def filledOrbitGraph (disc : Discrete seeds) (K : Subgroup G) (loops : CubicalOrbitLoops seeds disc K) :
    SimpleGraph (FilledOrbitVertex disc K) where
  Adj := FilledOrbitAdj disc K
  symm := by
    constructor
    rintro u v ⟨x,y,edge,a,b⟩
    exact ⟨y,x,edge.symm,b,a⟩
  loopless := by
    constructor
    intro u self
    have impossible := filled_orbit_adj_parity_flips disc K loops self
    exact (show (0 : ZMod 2)≠1 by decide) (by
      apply add_left_cancel (a:=filledVertexParity disc K loops u)
      simpa only [add_zero] using impossible)

/-- The parity difference between the two endpoints of a walk is
its length modulo two. -/
theorem filled_orbit_walk_parity (disc : Discrete seeds) (K : Subgroup G)
    (loops : CubicalOrbitLoops seeds disc K) {u v : FilledOrbitVertex disc K}
    (p : (filledOrbitGraph disc K loops).Walk u v) :
    filledVertexParity disc K loops v=filledVertexParity disc K loops u+(p.length : ZMod 2) := by
  induction p with
  | nil => simp
  | cons edge p ih =>
    rw [ih,filled_orbit_adj_parity_flips disc K loops edge,SimpleGraph.Walk.length_cons,Nat.cast_succ]
    ac_rfl

def filledWalkProjection (disc : Discrete seeds) (K : Subgroup G) (loops : CubicalOrbitLoops seeds disc K)
    {x y : Vertices seeds} :
    (principalGrading seeds).walkGraph.Walk x y →
    (filledOrbitGraph disc K loops).Walk (filledVertex disc K x) (filledVertex disc K y)
  | .nil => .nil
  | .cons (u:=a) (v:=b) edge tail =>
    .cons (show FilledOrbitAdj disc K (filledVertex disc K a) (filledVertex disc K b) from
      ⟨a,b,edge,rfl,rfl⟩) (filledWalkProjection disc K loops tail)

theorem filled_orbit_graph_connected (disc : Discrete seeds) (K : Subgroup G)
    (loops : CubicalOrbitLoops seeds disc K) : (filledOrbitGraph disc K loops).Connected := by
  let _ : Nonempty (FilledOrbitVertex disc K) := ⟨filledVertex disc K ⟨principal seeds 1,.refl _⟩⟩
  refine ⟨?_⟩
  intro u v
  obtain ⟨x,rfl⟩ := Quotient.mk_surjective u
  obtain ⟨y,rfl⟩ := Quotient.mk_surjective v
  have path := (principal_walk_exists_from_base x).symm.trans (principal_walk_exists_from_base y)
  exact ⟨filledWalkProjection disc K loops path.some⟩

theorem filled_orbit_adjacent_distances (disc : Discrete seeds) (K : Subgroup G)
    (loops : CubicalOrbitLoops seeds disc K)
    (o : FilledOrbitVertex disc K) {x y : FilledOrbitVertex disc K}
    (edge : (filledOrbitGraph disc K loops).Adj x y) :
    let D := (filledOrbitGraph disc K loops).dist o
    D x+1=D y ∨ D y+1=D x := by
  let H := filledOrbitGraph disc K loops
  have connected := filled_orbit_graph_connected disc K loops
  obtain ⟨p,xDist⟩ := (connected o x).exists_walk_length_eq_dist
  obtain ⟨q,yDist⟩ := (connected o y).exists_walk_length_eq_dist
  have xUpper := SimpleGraph.dist_le (q.append (.cons edge.symm .nil))
  have yUpper := SimpleGraph.dist_le (p.append (.cons edge .nil))
  simp only [SimpleGraph.Walk.length_append,SimpleGraph.Walk.length_cons,SimpleGraph.Walk.length_nil,
    Nat.zero_add,xDist,yDist] at xUpper yUpper
  have px := filled_orbit_walk_parity disc K loops p
  have py := filled_orbit_walk_parity disc K loops q
  rw [xDist] at px
  rw [yDist] at py
  have different : H.dist o x≠H.dist o y := by
    intro equal
    change (filledOrbitGraph disc K loops).dist o x=(filledOrbitGraph disc K loops).dist o y at equal
    rw [equal] at px
    have parity := (filled_orbit_adj_parity_flips disc K loops edge)
    rw [px,py] at parity
    exact (show (0 : ZMod 2)≠1 by decide) (by
      apply add_left_cancel (a:=filledVertexParity disc K loops o+((filledOrbitGraph disc K loops).dist o y : ZMod 2))
      simpa only [add_zero] using parity)
  change H.dist o x+1=H.dist o y ∨ H.dist o y+1=H.dist o x
  change H.dist o x≤H.dist o y+1 at xUpper
  change H.dist o y≤H.dist o x+1 at yUpper
  omega


end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_orbit_walk_parity

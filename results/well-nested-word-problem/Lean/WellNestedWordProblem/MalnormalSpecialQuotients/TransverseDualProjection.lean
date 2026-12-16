import WellNestedWordProblem.MalnormalSpecialQuotients.TransverseTreeReading
import WellNestedWordProblem.CubicalGeometry.FilledWallActions

/-! The transverse tree reading extends over the principal
component as an equivariant projection. Each tree edge with
both sides marked has actual dual edges above it. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open SimpleGraph WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.Walls.CubicalCenter
open MullerSchupp.GroupComparisons (GroupLaw)
attribute [local instance] Electric.Combing.toGroup
set_option maxHeartbeats 3300000
noncomputable section

variable {G T : Type} [GroupLaw G] {seeds : List (Set G)} {X : SimpleGraph T}
variable (project : G→T) (tree : X.IsTree)
variable (distinct : Function.Injective (transverseTrace (X:=X) project))
variable (included : ∀ d : X.Dart,transverseTrace project d∈orbits seeds)

include included in
theorem principal_reads_tree_vertex (g : G) : ReadsTreeVertex (X:=X) project (principal seeds g) (project g) :=
  fun d=>⟨And.right,fun h=>⟨included d,h⟩⟩

include tree distinct in
private theorem tree_reading_along_walk {a b : Orientation seeds} (p : (dualGraph seeds).Walk a b)
    {t : T} (start : ReadsTreeVertex (X:=X) project a t) : ∃ u,ReadsTreeVertex (X:=X) project b u := by
  induction p generalizing t with
  | nil => exact ⟨t,start⟩
  | cons step tail ih =>
    obtain ⟨u,known,_⟩ := tree_reading_moves_by_one_edge project tree distinct start step
    exact ih known

include tree distinct included in
def transverseDualProjection (v : Vertices seeds) : T :=
  (tree_reading_along_walk project tree distinct v.property.some (principal_reads_tree_vertex project included 1)).choose

local notation "P" => (transverseDualProjection project tree distinct included)

theorem transverse_projection_reads (v : Vertices seeds) : ReadsTreeVertex (X:=X) project v.val (P v) :=
  (tree_reading_along_walk project tree distinct v.property.some (principal_reads_tree_vertex project included 1)).choose_spec

theorem transverse_projection_on_principal (disc : Discrete seeds) (g : G) :
    P ⟨principal seeds g,principal_reachable disc 1 g⟩=project g :=
  tree_vertex_unique_from_reading project tree (transverse_projection_reads project tree distinct included _)
    (principal_reads_tree_vertex project included g)

theorem dual_step_projects_to_geometric_tree {a b : Vertices seeds} (edge : (dualGraph seeds).Adj a.val b.val) :
    P a=P b ∨ ∃ d : X.Dart,P a=d.fst ∧ P b=d.snd ∧
      discardedHalfspace edge=transverseTrace project d := by
  obtain ⟨u,atU,stays|⟨d,atD,atEnd,reads⟩⟩ := tree_reading_moves_by_one_edge project tree distinct
    (transverse_projection_reads project tree distinct included a) edge
  · exact .inl (stays.1.symm.trans (tree_vertex_unique_from_reading project tree atU
      (transverse_projection_reads project tree distinct included b)))
  · exact .inr ⟨d,atD,(tree_vertex_unique_from_reading project tree
      (transverse_projection_reads project tree distinct included b) atU).trans atEnd,reads⟩

theorem dual_step_reads_exact_tree_edge {a b : Vertices seeds} (edge : (dualGraph seeds).Adj a.val b.val)
    (d : X.Dart) (old : transverseTrace project d∈a.val.chosen) (new : transverseTrace project d∉b.val.chosen) :
    P a=d.fst ∧ P b=d.snd := by
  have different : P a≠P b := by
    intro h
    apply new
    exact (transverse_projection_reads project tree distinct included b d).mpr
      (h ▸ (transverse_projection_reads project tree distinct included a d).mp old)
  obtain ⟨e,atA,atB,read⟩ := (dual_step_projects_to_geometric_tree project tree distinct included edge).resolve_left different
  have same : e=d := distinct (read.symm.trans (discarded_of_difference edge old new))
  exact same ▸ ⟨atA,atB⟩

theorem transverse_projection_has_edge_lifts (disc : Discrete seeds)
    (nonempty : ∀ d : X.Dart,(transverseTrace project d).Nonempty) (d : X.Dart) :
    ∃ a b : Vertices seeds,(dualGraph seeds).Adj a.val b.val ∧ P a=d.fst ∧ P b=d.snd := by
  obtain ⟨g,yes⟩ := nonempty d
  obtain ⟨h,no⟩ := nonempty d.symm
  rw [transverse_trace_reverse project tree] at no
  let W := transverseTrace project d
  have atG : W∈(principal seeds g).chosen := ⟨included d,yes⟩
  have atH : W∉(principal seeds h).chosen := fun h=>no h.2
  have find {u v : Orientation seeds} (p : (dualGraph seeds).Walk u v)
      (reach : (dualGraph seeds).Reachable (principal seeds 1) u) (left : W∈u.chosen) (right : W∉v.chosen) :
      ∃ a b : Vertices seeds,(dualGraph seeds).Adj a.val b.val ∧ P a=d.fst ∧ P b=d.snd := by
    induction p with
    | nil => exact (right left).elim
    | @cons u y v edge tail ih =>
      by_cases hy : W∈y.chosen
      · exact ih (reach.trans edge.reachable) hy right
      · have reads := dual_step_reads_exact_tree_edge project tree distinct included
          (a:=⟨u,reach⟩) (b:=⟨y,reach.trans edge.reachable⟩) edge d left hy
        exact ⟨_,_,edge,reads⟩
  exact find (principal_reachable disc g h).some (principal_reachable disc 1 g) atG atH

variable [MulAction G T]
variable (moves : ∀ g : G,∀ {x y},X.Adj x y→X.Adj (g • x) (g • y))
variable (projectMoves : ∀ g h : G,project (g*h)=g • project h)

include projectMoves in
theorem shifted_transverse_trace (g : G) (d : X.Dart) :
    shifted g (transverseTrace project d)=transverseTrace project (translateTreeDart moves g d) := by
  ext a
  change transverseSign d (project (g⁻¹*a))=true ↔ transverseSign (translateTreeDart moves g d) (project a)=true
  have read := transverse_sign_moves moves g d (project (g⁻¹*a))
  rw [←projectMoves, mul_inv_cancel_left] at read
  rw [read]

include moves projectMoves in
theorem transverse_projection_equivariant (disc : Discrete seeds) (g : G) (v : Vertices seeds) :
    letI := vertexAction disc
    P (g • v)=g • P v := by
  let _ := vertexAction disc
  apply tree_vertex_unique_from_reading project tree (transverse_projection_reads project tree distinct included _)
  intro d
  let e := translateTreeDart moves g⁻¹ d
  have align : translateTreeDart moves g e=d :=
    Dart.ext _ _ (Prod.ext (smul_inv_smul g d.fst) (smul_inv_smul g d.snd))
  have sides := shifted_transverse_trace project moves projectMoves g e
  rw [align] at sides
  have reads := transverse_sign_moves moves g e (P v)
  rw [align] at reads
  change shifted g⁻¹ (transverseTrace project d)∈v.val.chosen ↔ transverseSign d (g • P v)=true
  rw [←sides,shift_inv_shift,reads]
  exact transverse_projection_reads project tree distinct included v e

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.transverse_projection_has_edge_lifts
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.transverse_projection_equivariant

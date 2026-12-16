import WellNestedWordProblem.RelativeSurfaceMaps.LoopBasis
import WellNestedWordProblem.RelativeSurfaceMaps.FoldedLoopReduction
import WNGraphPairSchreierSheets

/-! Embed the vertices of the original graph in the sheets of its
based loop subgroup. A smaller based subgroup projects its sheets to
these sheets by forgetting the additional coset distinctions. -/

namespace WellNestedWordProblem.GraphPair.Whitehead.Sheets

variable {G : Type} [Group G] {K L : Subgroup G}

/-- The projection of right Schreier sheets along subgroup inclusion. -/
def coarsen (below : K ≤ L) : Sheet K → Sheet L :=
  Quotient.lift (atSheet L) fun _ _ eq =>
    (same L).mpr (below ((QuotientGroup.rightRel_apply).mp eq))

theorem coarsen_at (below : K ≤ L) (x : G) : coarsen below (atSheet K x) = atSheet L x := rfl

end WellNestedWordProblem.GraphPair.Whitehead.Sheets

namespace WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes

open WellNestedWordProblem.GraphPair.Whitehead
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {V B E : Type} {src dst : E → V} {label : E → B}

/-- A path can be read in its reduced ambient word, with the same
initial and terminal vertices. -/
private theorem path_reduced_word [DecidableEq B] (folded : Folded src dst label)
    {u v : V} {g : FreeGroup B} (walk : g ∈ PathValues src dst label u v) :
    Route src dst label u v g.toWord := by
  obtain ⟨p,trace,rfl⟩ := walk
  have spelling_eq : FreeGroup.mk (rename label p) = value (spelling (l := label)) p := by
    rw [mk_eval,← WellNestedWordProblem.BassSerre.CyclicVertex.value_eq]
    exact rename_value ..
  rw [← spelling_eq,FreeGroup.toWord_mk]
  exact reduced_route src dst label folded ⟨p,trace,rfl⟩ FreeGroup.reduce.red

/-- A signed label word determines the endpoint of a route in a folded
graph once the starting point is given. -/
private theorem Route.endpoint_eq (folded : Folded src dst label)
    {u v v' : V} {p : Word B} (first : Route src dst label u v p)
    (second : Route src dst label u v' p) : v = v' := by
  induction p generalizing u with
  | nil =>
    obtain ⟨p,run,read⟩ := first
    obtain ⟨q,run',read'⟩ := second
    have ep : p = [] := List.length_eq_zero_iff.mp (by simpa [rename] using congrArg List.length read)
    have eq : q = [] := List.length_eq_zero_iff.mp (by simpa [rename] using congrArg List.length read')
    subst p
    subst q
    exact (nil_eq src dst run).symm.trans (nil_eq src dst run')
  | cons a p ih =>
    obtain ⟨b,s⟩ := a
    obtain ⟨e,read,start,tail⟩ := (cons_route src dst label).mp first
    obtain ⟨f,read',start',tail'⟩ := (cons_route src dst label).mp second
    have ends := start.symm.trans start'
    have edge : e = f := by
      cases s
      · exact folded.incoming e f (read.trans read'.symm) ends
      · exact folded.outgoing e f (read.trans read'.symm) ends
    subst f
    exact ih tail tail'

end WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.GraphPair.Whitehead.Sheets WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E : Type} {w : Multiword I E} (G : PeripheralGraph w)
variable (t : Choice G.src G.dst)

noncomputable def vertexSheet (v : G.V) : Sheet (G.loopGroup t.tree.root) :=
  atSheet _ (gauge t FreeGroup.of v)

theorem path_vertexSheet {v : G.V} {g : FreeGroup G.E'}
    (path : g ∈ PathValues G.src G.dst id t.tree.root v) :
    atSheet (G.loopGroup t.tree.root) g = G.vertexSheet t v := by
  apply (same _).mpr
  exact product_paths G.src G.dst id (gauge_path G.src G.dst id t v) (invert_path G.src G.dst id path)

/-- Actual vertices of a graph with its own edges as labels embed in
the sheets of its based subgroup. -/
theorem vertexSheet_injective [DecidableEq G.E'] : Function.Injective (G.vertexSheet t) := by
  intro u v eq
  let p := gauge t FreeGroup.of u
  let q := gauge t FreeGroup.of v
  have loop : q * p⁻¹ ∈ G.loopGroup t.tree.root := (same _).mp eq
  have x : p ∈ PathValues G.src G.dst id t.tree.root u := gauge_path G.src G.dst id t u
  have y : q ∈ PathValues G.src G.dst id t.tree.root v := gauge_path G.src G.dst id t v
  have q_at_u : q ∈ PathValues G.src G.dst id t.tree.root u := by
    have both := product_paths G.src G.dst id loop x
    change (q * p⁻¹) * p ∈ PathValues G.src G.dst id t.tree.root u at both
    simpa [mul_assoc] using both
  let folded : Folded G.src G.dst id := ⟨fun _ _ h _ => h,fun _ _ h _ => h⟩
  exact Route.endpoint_eq folded (path_reduced_word folded q_at_u) (path_reduced_word folded y)

end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.vertexSheet_injective

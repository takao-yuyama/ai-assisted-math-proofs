import WellNestedWordProblem.RelativeSurfaceMaps.BlockWeights
import WellNestedWordProblem.RelativeSurfaceMaps.BlockLocalLinks
import WellNestedWordProblem.RelativeSurfaceMaps.OrigamiBlockEquations
import WellNestedWordProblem.RelativeSurfaceMaps.InducedBlockLinks

/-! Maximization over realized graphs with essential origamis. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing

open WellNestedWordProblem.GraphPair WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.GraphPair.Whitehead.Displayed
open WellNestedWordProblem.SurfaceGraph.Spanning
open scoped BigOperators

variable {I E : Type} {w : Multiword I E}

def eligible (B : VertexBlock w) : Prop :=
  ∀ v : B.Vertex, let L := B.link v
    L.Uncut ∧ ∀ d e : L.V, L.component d = L.component e

/-- The admissible graph competitors, including the common boundary
degree and the actual locally injective quotient. -/
structure Competitor (w : Multiword I E) [Fintype I] where
  graph : PeripheralGraph w
  origami : graph.Origami
  essential : origami.Essential
  separated : origami.SeparatesVisits
  folded : let Q := origami.quotient (origami.global_of_local essential.local_consistency) separated
    Folded Q.src Q.dst Q.label
  edgesRead : graph.EdgesRead
  visited : ∀ v : graph.V, ∃ s : graph.Visit, graph.vertex s = v
  links : ∀ v : graph.V, let L := graph.localPiece v
    L.Uncut ∧ ∀ d e : L.V, L.component d = L.component e
  degree : ℕ
  positive : 0 < degree
  uniform : ∀ t : Tag w, Nat.card {v : graph.V // t ∈ graph.used v} = degree

variable [Fintype I]

abbrev BlockTypes (w : Multiword I E) := VertexBlock.Catalog w eligible

/-- A marked graph with an injective map to a folded graph supplies an
actual competitor as soon as its local links and boundary degree qualify. -/
theorem exists_competitor_of_projection {H G : PeripheralGraph w} (P : H.Projection G)
    (injective : ∀ u, Function.Injective (P.loopMap u)) (folded : Folded G.src G.dst G.label)
    (read : H.EdgesRead) (visited : ∀ v : H.V, ∃ s : H.Visit, H.vertex s = v)
    (links : ∀ v : H.V, let L := H.localPiece v
      L.Uncut ∧ ∀ d e : L.V, L.component d = L.component e)
    (n : ℕ) (positive : 0 < n) (uniform : ∀ t : Tag w,
      Nat.card {v : H.V // t ∈ H.used v} = n) :
    ∃ C : Competitor w, C.graph = H ∧ C.degree = n := by
  obtain ⟨A,essential,separated,foldedLabels⟩ := P.exists_origami_with_folded_labels injective folded
  exact ⟨⟨H,A,essential,separated,foldedLabels,read,visited,links,n,positive,uniform⟩,rfl,rfl⟩

namespace Competitor

variable [Fintype (BlockTypes w)] (P : Competitor w)

local notation "C" => (VertexBlock.Catalog.block : BlockTypes w → VertexBlock w)

/-- Passing to the finite catalogue retains both the degree and the Euler
defect of a given competitor. -/
theorem counts (base : Tag w) :
    ∃ x : BlockTypes w → ℕ, x ∈ solutions (defect (stars C) base) ∧ x ≠ 0 ∧
      rationalTotal (fun j => (C j).twiceEulerWeight) x = 2 * (P.graph.eulerDefect : ℚ) ∧
      ∀ t, total (fun j => (stars C).turns j t) x = P.degree := by
  classical
  let A := P.origami
  let global := A.global_of_local P.essential.local_consistency
  let B (u : A.VertexComponent) :=
    A.inducedBlock global P.separated u P.essential P.folded P.edgesRead P.visited
  let : Finite A.VertexComponent := Finite.of_surjective _ A.vertexComponent_surjective
  let := Fintype.ofFinite A.VertexComponent
  have good (u : A.VertexComponent) : eligible (B u) := by
    intro v
    exact A.inducedBlock_links global P.separated u P.essential P.folded P.edgesRead P.visited v
      (P.links v.val).1 (P.links v.val).2
  let name (u : A.VertexComponent) : BlockTypes w := ⟨(B u).signature,B u,good u,rfl⟩
  have same (u : A.VertexComponent) : (B u).signature = ((name u).block).signature :=
    (Classical.choose_spec (name u).property).2.symm
  have degree (t : Tag w) : Nat.card {u : A.VertexComponent // t ∈ (B u).phases} = P.degree :=
    (A.quotient_phase_count global P.separated t).trans (P.uniform t)
  let matchings := A.inducedBlockMatching global P.separated P.essential P.folded P.edgesRead P.visited
  have uniform (t : Tag w) : total (fun j => (stars C).turns j t) (number name) = P.degree :=
    (represented_degree C name same t).trans (degree t)
  refine ⟨number name, represented_solution C name same matchings base P.degree degree,?_,?_,uniform⟩
  · intro zero
    have eq := uniform base
    rw [zero] at eq
    have none : total (fun j => (stars C).turns j base) 0 = 0 := by simp [total]
    exact (Nat.ne_of_gt P.positive) (eq.symm.trans none)
  · rw [represented_weight C name same]
    have rank := A.sum_block_euler P.essential P.separated
    change (∑ u : A.VertexComponent, ((Nat.card (B u).edgeIncidence.Component : ℤ) - 2)) =
      2 * P.graph.eulerDefect at rank
    unfold VertexBlock.twiceEulerWeight
    exact_mod_cast rank

end Competitor

/-- Whenever the admissible class is nonempty, its maximal normalized
Euler defect is realized by an actual peripheral graph and essential origami. -/
theorem exists_maximal_competitor (base : Tag w) (existsCompetitor : Nonempty (Competitor w)) :
    ∃ M : Competitor w, ∀ H : Competitor w,
      (H.graph.eulerDefect : ℚ) / H.degree ≤ (M.graph.eulerDefect : ℚ) / M.degree := by
  classical
  let := Fintype.ofFinite (BlockTypes w)
  let C (j : BlockTypes w) := j.block
  have live : ∃ x ∈ solutions (defect (stars C) base), x ≠ 0 := by
    obtain ⟨x,feasible,nonzero,_,_⟩ := existsCompetitor.some.counts base
    exact ⟨x,feasible,nonzero⟩
  obtain ⟨x,feasible,nonzero,optimal⟩ :=
    maximal_star_counts (stars C) base (fun j => (C j).twiceEulerWeight) (turn_covered C) live
  obtain ⟨⟨matching⟩,balance⟩ := (equations_iff_matching C x base).mp feasible
  let n := total (fun j => (stars C).turns j base) x
  have positive : 0 < n := degree_pos (stars C) base (turn_covered C) feasible nonzero
  have use (t : Tag w) : Nat.card {u : Vertices x // t ∈ (C u.1).phases} = n :=
    (balance t).trans (turn_mass C x base)
  let M : Competitor w := {
    graph := matching.peripheral
    origami := matching.origami
    essential := matching.origami_essential
    separated := matching.origami_separates
    folded := matching.gluedQuotient_folded
    edgesRead := matching.peripheral_edgesRead
    visited := matching.peripheral_vertices_visited
    links := by
      rintro ⟨u,v⟩
      exact matching.local_links u v ((u.1.valid v).1) ((u.1.valid v).2)
    degree := n
    positive := positive
    uniform := fun t =>
      (Nat.card_congr (PeripheralGraph.Projection.visitVertices matching.peripheral t)).symm.trans
        ((Nat.card_congr (matching.peripheralPhaseEquiv t)).trans (use t)) }
  refine ⟨M,?_⟩
  intro H
  obtain ⟨y,comp,live,weight,degree⟩ := H.counts base
  have bound := optimal y comp live
  rw [weight,weight_realized C x matching,degree base] at bound
  change (2 * (H.graph.eulerDefect : ℚ)) / H.degree ≤
    (2 * (M.graph.eulerDefect : ℚ)) / M.degree at bound
  exact le_of_mul_le_mul_left (a := (2 : ℚ)) (by simpa only [mul_div_assoc] using bound) (by norm_num)

end WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.exists_competitor_of_projection
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.Competitor.counts
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.exists_maximal_competitor

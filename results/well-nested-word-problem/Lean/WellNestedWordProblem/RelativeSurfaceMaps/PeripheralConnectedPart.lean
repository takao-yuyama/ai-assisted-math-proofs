import WellNestedWordProblem.RelativeSurfaceMaps.DisjointVisitCovers
import WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes

/-! Restrict a peripheral graph to one union of graph components.
Both the chosen components and their complement keep each edge and
each peripheral visit on exactly one side. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

open WellNestedWordProblem.GraphPair.Whitehead
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E : Type} {w : Multiword I E} (G : PeripheralGraph w)

/-- A predicate closed under both endpoints of each edge. -/
def EdgeClosed (S : Set G.V) : Prop := ∀ e, G.src e ∈ S ↔ G.dst e ∈ S

variable (S : Set G.V) (closed : G.EdgeClosed S)

theorem EdgeClosed.compl {S : Set G.V} (h : G.EdgeClosed S) : G.EdgeClosed Sᶜ :=
  fun e => not_congr (h e)

include closed in
private theorem regionEnd_mem (a : Lit G.E') :
    initialEnd G.src G.dst a ∈ S ↔ G.src a.1 ∈ S := by
  rcases a with ⟨e,b⟩
  cases b
  · exact (closed e).symm
  · rfl

include closed in
private theorem region_next_mem (s : G.Visit) : G.vertex s ∈ S ↔ G.vertex (G.next s) ∈ S := by
  change initialEnd G.src G.dst (G.dart s) ∈ S ↔ initialEnd G.src G.dst (G.dart (G.next s)) ∈ S
  rw [← G.step s]
  exact (G.regionEnd_mem S closed (G.dart s)).trans (G.regionEnd_mem S closed (flip (G.dart s))).symm

private abbrev RegionEdge := {e : G.E' // G.src e ∈ S}
private abbrev RegionVisit := {s : G.Visit // G.vertex s ∈ S}

private def regionSrc (e : G.RegionEdge S) : S := ⟨G.src e.val,e.property⟩
private def regionDst (e : G.RegionEdge S) : S := ⟨G.dst e.val,(closed e.val).mp e.property⟩

private def regionDart (s : G.RegionVisit S) : Lit (G.RegionEdge S) :=
  (⟨(G.dart s.val).1,(G.regionEnd_mem S closed (G.dart s.val)).mp s.property⟩,(G.dart s.val).2)

private theorem regionEnd_val (a : Lit (G.RegionEdge S)) :
    (initialEnd (G.regionSrc S) (G.regionDst S closed) a).val =
      initialEnd G.src G.dst (a.1.val,a.2) := by
  rcases a with ⟨e,b⟩
  cases b <;> rfl

/-- Keep precisely the vertices, edges and visits on one side of a
partition by graph components. -/
def restrict : PeripheralGraph w where
  V := S
  E' := G.RegionEdge S
  Visit := G.RegionVisit S
  src := G.regionSrc S
  dst := G.regionDst S closed
  label e := G.label e.val
  next := Equiv.subtypeEquiv G.next (G.region_next_mem S closed)
  dart := G.regionDart S closed
  phase s := G.phase s.val
  step s := by
    apply Subtype.ext
    rw [G.regionEnd_val S closed,G.regionEnd_val S closed]
    exact G.step s.val
  phase_next s := G.phase_next s.val
  dart_label s := G.dart_label s.val
  separated := by
    intro s t site phase
    apply Subtype.ext
    have eq := congrArg Subtype.val site
    rw [G.regionEnd_val S closed,G.regionEnd_val S closed] at eq
    exact G.separated eq phase

theorem restrict_vertex (s : (G.restrict S closed).Visit) :
    ((G.restrict S closed).vertex s).val = G.vertex s.val :=
  G.regionEnd_val S closed (G.regionDart S closed s)

/-- The two restrictions recover the old graph with bijections on
vertices, physical edges and positions of every peripheral loop. -/
noncomputable def restrictionProjection :
    Projection ((G.restrict S closed).disjointSum (G.restrict Sᶜ (EdgeClosed.compl G closed))) G where
  vertexMap := Sum.elim Subtype.val Subtype.val
  edgeMap := Sum.elim Subtype.val Subtype.val
  visitMap := open Classical in Equiv.sumCompl (fun s : G.Visit => G.vertex s ∈ S)
  source := by rintro (e|e) <;> rfl
  target := by rintro (e|e) <;> rfl
  label := by rintro (e|e) <;> rfl
  next := by rintro (s|s) <;> rfl
  dart := by rintro (s|s) <;> exact Prod.eta (G.dart s.val)
  phase := by rintro (s|s) <;> rfl

theorem restriction_vertices_bijective : Function.Bijective (G.restrictionProjection S closed).vertexMap := by
  classical
  exact (Equiv.sumCompl (fun v : G.V => v ∈ S)).bijective

theorem restriction_edges_bijective : Function.Bijective (G.restrictionProjection S closed).edgeMap := by
  classical
  exact (Equiv.sumCompl (fun e : G.E' => G.src e ∈ S)).bijective

/-- The property that every vertex occurs on a peripheral loop
passes through a bijection of both vertices and visits. -/
theorem Projection.visited_of_vertex_injective {H Q : PeripheralGraph w} (P : Projection H Q)
    (injective : Function.Injective P.vertexMap)
    (visited : ∀ v : Q.V, ∃ s, Q.vertex s = v) (u : H.V) :
    ∃ s : H.Visit, H.vertex s = u := by
  obtain ⟨s,at_⟩ := visited (P.vertexMap u)
  obtain ⟨r,rfl⟩ := P.visitMap.surjective s
  exact ⟨r,injective ((P.vertex r).trans at_)⟩

section Component

variable (c : Cluster G.src G.dst)

theorem componentClosed : G.EdgeClosed {v | component G.src G.dst v = c} :=
  fun e => Iff.of_eq (congrArg (fun u => u = c) (ends_together G.src G.dst e))

/-- The graph and peripheral multicycle of one actual connected component. -/
def connectedPart : PeripheralGraph w :=
  G.restrict {v | component G.src G.dst v = c} (G.componentClosed c)

theorem connectedPart_spanning (v : (G.connectedPart c).V) :
    ∃ t : Choice (G.connectedPart c).src (G.connectedPart c).dst, t.tree.root = v :=
  spans G.src G.dst c v

end Component

end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.restrictionProjection
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.connectedPart_spanning

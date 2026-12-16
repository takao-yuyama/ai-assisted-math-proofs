import WellNestedWordProblem.RelativeSurfaceMaps.FoldedPeripheralComparison

/-! Maps of finite graphs that keep a marked peripheral cycle at every
position. The vertex and edge maps are allowed to identify copies. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

open WellNestedWordProblem.GraphPair WellNestedWordProblem.GraphPair.Whitehead
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E : Type} {w : Multiword I E}

/-- A graph map with an identification of the peripheral visits. -/
structure Projection (H G : PeripheralGraph w) where
  vertexMap : H.V → G.V
  edgeMap : H.E' → G.E'
  visitMap : H.Visit ≃ G.Visit
  source : ∀ e, vertexMap (H.src e) = G.src (edgeMap e)
  target : ∀ e, vertexMap (H.dst e) = G.dst (edgeMap e)
  label : ∀ e, G.label (edgeMap e) = H.label e
  next : ∀ s, visitMap (H.next s) = G.next (visitMap s)
  dart : ∀ s, (edgeMap (H.dart s).1, (H.dart s).2) = G.dart (visitMap s)
  phase : ∀ s, G.phase (visitMap s) = H.phase s

namespace Projection

variable {K H G : PeripheralGraph w}

def id (G : PeripheralGraph w) : Projection G G where
  vertexMap v := v
  edgeMap e := e
  visitMap := Equiv.refl _
  source _ := rfl
  target _ := rfl
  label _ := rfl
  next _ := rfl
  dart _ := Prod.eta _
  phase _ := rfl

def trans (Q : Projection K H) (P : Projection H G) : Projection K G where
  vertexMap v := P.vertexMap (Q.vertexMap v)
  edgeMap e := P.edgeMap (Q.edgeMap e)
  visitMap := Q.visitMap.trans P.visitMap
  source e := (congrArg P.vertexMap (Q.source e)).trans (P.source (Q.edgeMap e))
  target e := (congrArg P.vertexMap (Q.target e)).trans (P.target (Q.edgeMap e))
  label e := (P.label (Q.edgeMap e)).trans (Q.label e)
  next s := (congrArg P.visitMap (Q.next s)).trans (P.next (Q.visitMap s))
  dart s := (congrArg (fun d : Lit H.E' => (P.edgeMap d.1,d.2)) (Q.dart s)).trans
    (P.dart (Q.visitMap s))
  phase s := (P.phase (Q.visitMap s)).trans (Q.phase s)

variable (P : Projection H G)

def dartMap (d : Lit H.E') : Lit G.E' := (P.edgeMap d.1,d.2)
def flagMap (f : WellNestedWordProblem.GraphPair.Flag H.Visit) : WellNestedWordProblem.GraphPair.Flag G.Visit := (P.visitMap f.1,f.2)

theorem dartMap_flip (d : Lit H.E') :
    P.dartMap (flip d) = flip (P.dartMap d) := rfl

theorem origin (d : Lit H.E') :
    P.vertexMap (initialEnd H.src H.dst d) = initialEnd G.src G.dst (P.dartMap d) := by
  rcases d with ⟨e,b⟩
  cases b
  · exact P.target e
  · exact P.source e

theorem vertex (s : H.Visit) :
    P.vertexMap (H.vertex s) = G.vertex (P.visitMap s) :=
  (P.origin _).trans (congrArg (initialEnd G.src G.dst) (P.dart s))

theorem prev (s : H.Visit) :
    P.visitMap (H.next.symm s) = G.next.symm (P.visitMap s) := by
  apply G.next.injective
  rw [← P.next, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem flag (f : WellNestedWordProblem.GraphPair.Flag H.Visit) :
    P.dartMap (H.flagDart f) = G.flagDart (P.flagMap f) := by
  rcases f with ⟨s,b⟩
  cases b
  · change flip (P.dartMap (H.dart (H.next.symm s))) = flip (G.dart (G.next.symm (P.visitMap s)))
    rw [show P.dartMap (H.dart (H.next.symm s)) = G.dart (P.visitMap (H.next.symm s)) from P.dart _,
      P.prev]
  · exact P.dart _

section

variable [Fintype I]

/-- For a fixed turn, distinct visits always contribute distinct vertices. -/
noncomputable def visitVertices (G : PeripheralGraph w) (t : Tag w) :
    {s : G.Visit // G.phase s = t} ≃ {v : G.V // t ∈ G.used v} := by
  let loc (s : {s : G.Visit // G.phase s = t}) : {v : G.V // t ∈ G.used v} :=
    ⟨G.vertex s.val, G.mem_used.mpr ⟨s.val,rfl,s.property⟩⟩
  refine Equiv.ofBijective loc ⟨?_,?_⟩
  · intro s u h
    exact Subtype.ext (G.separated (congrArg Subtype.val h) (s.property.trans u.property.symm))
  · intro v
    obtain ⟨s, place, phase⟩ := G.mem_used.mp v.property
    exact ⟨⟨s,phase⟩,Subtype.ext place⟩

include P in
/-- Identifying the visits preserves the degree at every marked turn. -/
theorem phase_count (t : Tag w) :
    Nat.card {v : H.V // t ∈ H.used v} = Nat.card {v : G.V // t ∈ G.used v} := by
  let e : {s : H.Visit // H.phase s = t} ≃ {s : G.Visit // G.phase s = t} :=
    Equiv.subtypeEquiv P.visitMap (fun s => by rw [P.phase])
  exact Nat.card_congr (((visitVertices H t).symm.trans e).trans (visitVertices G t))

end
end Projection
end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Projection.flag
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Projection.phase_count

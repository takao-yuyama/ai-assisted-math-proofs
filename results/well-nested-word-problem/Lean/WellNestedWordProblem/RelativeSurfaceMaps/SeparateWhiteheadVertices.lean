import WellNestedWordProblem.RelativeSurfaceMaps.PeripheralUnfoldCut

/-! Split each physical vertex along the connected components of its
Whitehead graph. The old graph is recovered by identifying those vertices
and neither the physical edges nor the peripheral visits change. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

open WellNestedWordProblem.GraphPair WellNestedWordProblem.GraphPair.Whitehead
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E : Type} [Fintype I] {w : Multiword I E} (G : PeripheralGraph w)

/-- One vertex for each connected component of an old Whitehead graph. -/
abbrev SplitVertex := Σ v : G.V, (G.localPiece v).Component

variable (read : G.EdgesRead)

/-- Place a directed edge at its Whitehead component. -/
noncomputable def splitVertex (d : Lit G.E') : G.SplitVertex :=
  ⟨initialEnd G.src G.dst d,
    (G.localPiece _).component (G.oriented ⟨d.1,read d.1⟩ d.2)⟩

theorem splitVertex_at {v : G.V} (d : G.Darts v) :
    G.splitVertex read d.val = ⟨v,(G.localPiece v).component d⟩ := by
  rcases d with ⟨d,seen⟩
  have place : initialEnd G.src G.dst d = v := G.dart_origin v ⟨d,seen⟩
  subst v
  rfl

theorem splitVertex_flag (s : G.Visit) (b : Bool) {v : G.V} (site : G.vertex s = v)
    (h : G.phase s ∈ G.used v) :
    G.splitVertex read (G.flagDart (s,b)) =
      ⟨v,(G.localPiece v).component ((G.localPiece v).endpoint (G.phase s) h b)⟩ := by
  let end_ := (G.localPiece v).endpoint (G.phase s) h b
  have seen : end_.val = G.flagDart (s,b) := by
    change G.flagDart (G.visitOf v (G.phase s) h,b) = _
    rw [G.visit_eq v (G.phase s) h s site rfl]
  exact (congrArg (G.splitVertex read) seen.symm).trans (G.splitVertex_at read end_)

private theorem splitVertex_turn (s : G.Visit) :
    G.splitVertex read (G.flagDart (s,true)) = G.splitVertex read (G.flagDart (s,false)) := by
  let h : G.phase s ∈ G.used (G.vertex s) := G.mem_used.mpr ⟨s,rfl,rfl⟩
  rw [G.splitVertex_flag read s true rfl h,G.splitVertex_flag read s false rfl h]
  exact congrArg (Sigma.mk (G.vertex s)) ((G.localPiece (G.vertex s)).turn_component (G.phase s) h)

private theorem split_initialEnd (d : Lit G.E') :
    initialEnd (fun e => G.splitVertex read (e,true)) (fun e => G.splitVertex read (e,false)) d =
      G.splitVertex read d := by
  rcases d with ⟨e,b⟩
  cases b <;> rfl

/-- The same peripheral multicycle on the graph with separated
Whitehead components. -/
noncomputable def splitWhitehead : PeripheralGraph w where
  V := G.SplitVertex
  E' := G.E'
  Visit := G.Visit
  finiteV := by
    let _ (v : G.V) : Finite (G.localPiece v).Component := by
      let _ : Finite (G.localPiece v).V := by
        change Finite (G.Darts v)
        infer_instance
      exact Finite.of_surjective (G.localPiece v).component fun q => Quot.mk_surjective q
    infer_instance
  src e := G.splitVertex read (e,true)
  dst e := G.splitVertex read (e,false)
  label := G.label
  next := G.next
  dart := G.dart
  phase := G.phase
  step s := by
    rw [G.split_initialEnd read,G.split_initialEnd read]
    have past : G.flagDart (G.next s,false) = flip (G.dart s) := G.flag_cross (s,true)
    exact (congrArg (G.splitVertex read) past.symm).trans (G.splitVertex_turn read (G.next s)).symm
  phase_next := G.phase_next
  dart_label := G.dart_label
  separated := by
    intro s t site phase
    rw [G.split_initialEnd read,G.split_initialEnd read] at site
    exact G.separated (congrArg Sigma.fst site) phase

theorem splitWhitehead_origin (d : Lit G.E') :
    initialEnd (G.splitWhitehead read).src (G.splitWhitehead read).dst d = G.splitVertex read d :=
  G.split_initialEnd read d

/-- The exact identification of the split vertices in the old graph. -/
noncomputable def splitWhiteheadProjection : Projection (G.splitWhitehead read) G where
  vertexMap := Sigma.fst
  edgeMap := id
  visitMap := Equiv.refl _
  source _ := rfl
  target _ := rfl
  label _ := rfl
  next _ := rfl
  dart _ := Prod.eta _
  phase _ := rfl

theorem splitWhitehead_visit_flag (s : G.Visit) (b : Bool) :
    (G.splitWhitehead read).vertex s = G.splitVertex read (G.flagDart (s,b)) :=
  (G.splitWhitehead_origin read (G.dart s)).trans (by
    cases b
    · exact G.splitVertex_turn read s
    · rfl)

theorem splitWhitehead_vertices_visited (u : (G.splitWhitehead read).V) :
    ∃ s : (G.splitWhitehead read).Visit, (G.splitWhitehead read).vertex s = u := by
  obtain ⟨v,c⟩ := u
  obtain ⟨d,hit⟩ := Quot.mk_surjective (r := (G.localPiece v).Adjacent) c
  obtain ⟨⟨s,b⟩,_,seen⟩ := d.property
  refine ⟨s,(G.splitWhitehead_visit_flag read s b).trans ?_⟩
  exact (congrArg (G.splitVertex read) seen).trans
    ((G.splitVertex_at read d).trans (congrArg (Sigma.mk v) hit))

theorem splitWhiteheadProjection_surjective (visited : ∀ v : G.V, ∃ s, G.vertex s = v) :
    Function.Surjective (G.splitWhiteheadProjection read).vertexMap := by
  intro v
  obtain ⟨s,here⟩ := visited v
  exact ⟨(G.splitWhitehead read).vertex s,((G.splitWhiteheadProjection read).vertex s).trans here⟩

end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.splitWhiteheadProjection
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.splitWhitehead_vertices_visited

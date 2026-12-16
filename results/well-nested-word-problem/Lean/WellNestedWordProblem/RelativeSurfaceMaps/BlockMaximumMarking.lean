import WellNestedWordProblem.RelativeSurfaceMaps.BlockMaximum

/-! A minimizing marking gives a degree-one competitor and hence a real maximum
for a freely indecomposable marked free pair. -/

namespace WellNestedWordProblem.GraphPair.LocalPiece.Chart

open WellNestedWordProblem.GraphPair

variable {T E : Type} {next : Equiv.Perm T} {dir : T → Direction E}
variable {P : Physical (next := next) (dir := dir)} (C : P.Chart)

/-- Transport the incidence conditions back from a chart to its physical graph. -/
theorem uncut_of_irreducible (good : C.piece.Irreducible) : P.Uncut := by
  constructor
  · intro t h eq
    exact good.distinct t h ((C.endpoints t h false).symm.trans
      ((congrArg C.coord eq).trans (C.endpoints t h true)))
  · intro v
    obtain ⟨f,g,ne,hf,hg⟩ := good.no_leaf (C.coord v)
    exact ⟨f,g,ne,C.coord.injective ((C.commutes f).trans hf),
      C.coord.injective ((C.commutes g).trans hg)⟩
  · intro q color u v uq vq nu nv different
    obtain ⟨t,h,site,l,r,colours⟩ := good.no_cut (C.coord q) (color ∘ C.coord.symm)
      (C.coord u) (C.coord v) (congrArg C.components uq) (congrArg C.components vq)
      (fun eq => nu (C.coord.injective eq)) (fun eq => nv (C.coord.injective eq))
      (by simpa only [Function.comp_apply,Equiv.symm_apply_apply] using different)
    have ends (b : Bool) : C.coord.symm (C.piece.atTurn t h b) = P.endpoint t h b :=
      (congrArg C.coord.symm (C.endpoints t h b).symm).trans (C.coord.symm_apply_apply _)
    refine ⟨t,h,C.components.injective ?_,?_,?_,?_⟩
    · change Piece.site C.piece (C.coord (P.endpoint t h true)) = Piece.site C.piece (C.coord q)
      exact (congrArg (Piece.site C.piece) (C.endpoints t h true)).trans site
    · intro eq
      exact l ((C.endpoints t h false).symm.trans (congrArg C.coord eq))
    · intro eq
      exact r ((C.endpoints t h true).symm.trans (congrArg C.coord eq))
    · simpa only [Function.comp_apply,ends] using colours

end WellNestedWordProblem.GraphPair.LocalPiece.Chart

namespace WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing

open WellNestedWordProblem.GraphPair WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E : Type} {w : Multiword I E} [Finite E]

/-- The rose with one peripheral visit at every position of the multiword. -/
private def rose : PeripheralGraph w where
  V := Unit
  E' := E
  Visit := Tag w
  src _ := ()
  dst _ := ()
  label := id
  next := cyclicNext w
  dart := cyclicDir w
  phase := id
  step _ := Subsingleton.elim _ _
  phase_next _ := rfl
  dart_label _ := rfl
  separated _ eq := eq

private theorem rose_edgesRead (support : FullSupport w) : (rose (w := w)).EdgesRead := by
  intro e
  obtain ⟨i,d,hit,label⟩ := support e
  obtain ⟨k,read⟩ := List.mem_iff_get.mp hit
  exact ⟨⟨i,k⟩,(congrArg Prod.fst read).trans label⟩

variable [Fintype I]

private theorem rose_uses (v : (rose (w := w)).V) (t : Tag w) :
    t ∈ (rose (w := w)).used v :=
  (rose (w := w)).mem_used.mpr ⟨t,Subsingleton.elim (α := Unit) _ _,rfl⟩

private theorem rose_links [Nontrivial E] (support : FullSupport w)
    (connected : ConnectedTurns w) (uncut : ∀ a, ConnectedAfter w a)
    (immersed : ∀ i, ∀ z ∈ ring (w i), z.1 ≠ z.2) (v : (rose (w := w)).V) :
    let L := (rose (w := w)).localPiece v
    L.Uncut ∧ ∀ d e : L.V, L.component d = L.component e := by
  let P := (rose (w := w)).localPiece v
  let C := P.chart
  have names : Function.Injective P.imageGerm := by
    intro a b eq
    exact Subtype.ext eq
  have full : FullRose (cyclicNext w) (cyclicDir w) C.piece := by
    refine ⟨rose_uses v,?_⟩
    intro f g
    let a : Active P.used := ⟨f,rose_uses v f.1⟩
    let b : Active P.used := ⟨g,rose_uses v g.1⟩
    exact (C.same_owner a b).trans ⟨fun h =>
      (P.maps_to a).symm.trans ((congrArg P.imageGerm h).trans (P.maps_to b)),
      fun h => names ((P.maps_to a).trans (h.trans (P.maps_to b).symm))⟩
  refine ⟨C.uncut_of_irreducible (full_irreducible full support connected uncut immersed),?_⟩
  intro a b
  exact C.components.injective (full.one_site support connected (C.coord a) (C.coord b))

private theorem rose_competitor [Nontrivial E] (support : FullSupport w)
    (connected : ConnectedTurns w) (uncut : ∀ a, ConnectedAfter w a)
    (immersed : ∀ i, ∀ z ∈ ring (w i), z.1 ≠ z.2) (base : Tag w) :
    Nonempty (Competitor w) := by
  let G := rose (w := w)
  have injective (u : G.V) : Function.Injective ((PeripheralGraph.Projection.id G).loopMap u) := by
    rw [PeripheralGraph.Projection.loopMap_id]
    exact Function.injective_id
  have folded : Folded G.src G.dst G.label :=
    ⟨fun _ _ h _ => h,fun _ _ h _ => h⟩
  have visited (u : G.V) : ∃ s, G.vertex s = u := ⟨base,Subsingleton.elim (α := Unit) _ _⟩
  have uniform (t : Tag w) : Nat.card {v : G.V // t ∈ G.used v} = 1 := by
    let e : {v : G.V // t ∈ G.used v} ≃ Unit :=
      Equiv.ofBijective Subtype.val ⟨Subtype.val_injective,fun v => ⟨⟨v,rose_uses v t⟩,rfl⟩⟩
    exact (Nat.card_congr e).trans Nat.card_unique
  obtain ⟨C,_,_⟩ := exists_competitor_of_projection (PeripheralGraph.Projection.id G) injective folded
    (rose_edgesRead support) visited (rose_links support connected uncut immersed) 1 Nat.one_pos uniform
  exact ⟨C⟩

namespace Competitor

/-- Read the ambient labels of a based loop in the source graph. -/
def labeledLoops (P : Competitor w) (v : P.graph.V) :
    P.graph.loopGroup v →* FreeGroup E :=
  (FreeGroup.map P.graph.label).comp (P.graph.loopGroup v).subtype

omit [Finite E] in
/-- The origami and its folded quotient give an injective ambient
homomorphism for every based loop group of the competitor. -/
theorem labeledLoops_injective (P : Competitor w) (v : P.graph.V) :
    Function.Injective (P.labeledLoops v) := by
  let A := P.origami
  let global := A.global_of_local P.essential.local_consistency
  let Q := A.quotient global P.separated
  let proj := A.projection global P.separated
  have label : (FreeGroup.map Q.label).comp proj.edgeHom = FreeGroup.map P.graph.label := by
    apply FreeGroup.ext_hom
    intro e
    change FreeGroup.map Q.label (FreeGroup.lift (FreeGroup.of ∘ proj.edgeMap) (FreeGroup.of e)) =
      FreeGroup.map P.graph.label (FreeGroup.of e)
    simp only [FreeGroup.lift_apply_of,Function.comp_apply,FreeGroup.map.of]
    exact congrArg FreeGroup.of (proj.label e)
  have mapped (g : P.graph.loopGroup v) :
      P.labeledLoops v g = FreeGroup.map Q.label (proj.loopMap v g).val :=
    (DFunLike.congr_fun label g.val).symm
  have qInj := PeripheralGraph.folded_map_injective (H := Q) P.folded (proj.vertexMap v)
  have hInj : Function.Injective (proj.loopMap v) :=
    A.quotient_loopMap_injective P.essential P.separated v
  intro g h eq
  exact hInj (qInj ((mapped g).symm.trans (eq.trans (mapped h))))

end Competitor

/-- The maximum in the marked graph class exists after minimizing the
relative free marking. -/
theorem exists_maximum_at_marking [Nontrivial E] (w : Multiword I E) (irreducible : ¬ HasFreeSplitting w) :
    ∃ v : Multiword I E, Represents w v ∧ ∃ M : Competitor v, ∀ H : Competitor v,
      (H.graph.eulerDefect : ℚ) / H.degree ≤ (M.graph.eulerDefect : ℚ) / M.degree := by
  classical
  obtain ⟨v,rep,min⟩ := minimize w
  have nonsplit : ¬ SplitsBasis v := fun h => irreducible (free_splitting rep h)
  have support := support_of_nonsplit nonsplit
  have conn := connected min support nonsplit
  obtain ⟨i,d,mem,_⟩ := support (Classical.arbitrary E)
  obtain ⟨k,_⟩ := List.mem_iff_get.mp mem
  let base : Tag v := ⟨i,k⟩
  exact ⟨v,rep,exists_maximal_competitor base
    (rose_competitor support conn (no_cut_vertex min conn) (immersed min) base)⟩

end WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing

#print axioms WellNestedWordProblem.GraphPair.LocalPiece.Chart.uncut_of_irreducible
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.Competitor.labeledLoops_injective
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.exists_maximum_at_marking

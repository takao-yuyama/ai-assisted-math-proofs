import WellNestedWordProblem.RelativeSurfaceMaps.PeripheralProjection
import WNSurfaceGraphIntermediateWords

/-! Regard the source and the folded middle of a catalogue realization
as peripheral graphs. The existing block-forgetting map is a projection
which preserves the individual visits. -/

namespace WellNestedWordProblem.GraphPair.Whitehead.Realization

open WellNestedWordProblem.RelativeSurfaceMaps WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E : Type} [Fintype I] [Fintype E] {w : Multiword I E} (M : Realization w)

omit [Fintype I] [Fintype E] in
private theorem middle_start (q : (system w).Corner M.count) :
    initialEnd (system w).firstSite ((system w).lastSite M.gluing) ((system w).physical M.gluing q) = q.2.val :=
  ((system w).at_first M.gluing _).trans ((system w).middle_corner M.gluing q true)

/-- The actual immersed middle graph of a catalogue realization, with
its distinguished peripheral multicycle. -/
noncomputable def middlePeripheral : PeripheralGraph w where
  V := Vertices M.count
  E' := (system w).MiddleEdge M.count
  Visit := (system w).Corner M.count
  src := (system w).firstSite
  dst := (system w).lastSite M.gluing
  label := Sigma.fst
  next := (system w).ordinary.cycles M.gluing
  dart := (system w).physical M.gluing
  phase := Sigma.fst
  step q := by
    trans (((system w).ordinary.cycles M.gluing) q).2.val
    · rw [SplitPattern.physical, (system w).at_last M.gluing, ((system w).middleDiagram M.gluing).follows, (system w).middle_corner]
      rfl
    · exact (M.middle_start _).symm
  phase_next := (system w).ordinary.cycles_lift M.gluing
  dart_label := (system w).raw_label M.gluing
  separated := by
    rintro ⟨t,p⟩ ⟨u,q⟩ pos phase
    change t = u at phase
    subst u
    exact congrArg (Sigma.mk t) (Subtype.ext
      (((M.middle_start ⟨t,p⟩).symm.trans pos).trans (M.middle_start ⟨t,q⟩)))

theorem middlePeripheral_folded :
    Folded M.middlePeripheral.src M.middlePeripheral.dst M.middlePeripheral.label :=
  (system w).middle_folded M.gluing

theorem middlePeripheral_degree (t : Tag w) :
    Nat.card {v : M.middlePeripheral.V // t ∈ M.middlePeripheral.used v} = M.degree := by
  let e : {s : M.middlePeripheral.Visit // M.middlePeripheral.phase s = t} ≃
      (system w).ordinary.Occupied M.count t := Equiv.sigmaSubtype t
  exact (Nat.card_congr ((Projection.visitVertices M.middlePeripheral t).symm.trans e)).trans
    (M.sheets t)

private noncomputable def sourceDart (q : (system w).Corner M.count) : Lit ((system w).Edge M.count) :=
  SplitPattern.dartLetter (((system w).cornerDiagram M.gluing).dart q true)

omit [Fintype I] [Fintype E] in
private theorem source_initialEnd (d : WellNestedWordProblem.SurfaceGraph.Ribbon.Darts ((system w).Edge M.count)) :
    initialEnd (system w).initial ((system w).terminal M.gluing) (SplitPattern.dartLetter d) = (system w).incident M.gluing d := by
  cases d <;> rfl

omit [Fintype I] [Fintype E] in
private theorem source_terminalEnd (d : WellNestedWordProblem.SurfaceGraph.Ribbon.Darts ((system w).Edge M.count)) :
    initialEnd (system w).initial ((system w).terminal M.gluing) (flip (SplitPattern.dartLetter d)) =
      (system w).incident M.gluing d.swap := by
  cases d <;> rfl

omit [Fintype I] [Fintype E] in
private theorem source_start (q : (system w).Corner M.count) :
    initialEnd (system w).initial ((system w).terminal M.gluing) (M.sourceDart q) = (system w).cornerSite q :=
  (M.source_initialEnd _).trans ((system w).turn_at_vertex M.gluing q.2 true)

omit [Fintype I] [Fintype E] in
private theorem source_label (q : (system w).Corner M.count) :
    ((M.sourceDart q).1.1,(M.sourceDart q).2) = cyclicDir w q.1 := by
  have h := (system w).corner_label M.gluing q true
  change (system w).readGerm (((system w).cornerDiagram M.gluing).dart q true) = cyclicDir w q.1 at h
  rw [← h]
  unfold sourceDart
  cases ((system w).cornerDiagram M.gluing).dart q true <;> rfl

/-- The source graph before forgetting the Whitehead component of a
vertex and the incident block of an edge. -/
noncomputable def sourcePeripheral : PeripheralGraph w where
  V := (system w).V M.count
  E' := (system w).Edge M.count
  Visit := (system w).Corner M.count
  src := (system w).initial
  dst := (system w).terminal M.gluing
  label := Sigma.fst
  next := (system w).ordinary.cycles M.gluing
  dart := M.sourceDart
  phase := Sigma.fst
  step q := by
    rw [sourceDart, M.source_terminalEnd, ((system w).cornerDiagram M.gluing).follows]
    exact ((system w).turn_at_vertex M.gluing (((system w).ordinary.cycles M.gluing) q).2 false).trans
      (M.source_start _).symm
  phase_next := (system w).ordinary.cycles_lift M.gluing
  dart_label := M.source_label
  separated := by
    intro p q pos phase
    have atCorner := ((M.source_start p).symm.trans pos).trans (M.source_start q)
    exact M.middlePeripheral.separated
      ((M.middle_start p).trans ((congrArg Sigma.fst atCorner).trans (M.middle_start q).symm)) phase

/-- The folded maximum now has a projection in the same graph model
as the unfolded Schreier competitors. -/
noncomputable def peripheralProjection : Projection M.sourcePeripheral M.middlePeripheral where
  vertexMap := Sigma.fst
  edgeMap := (system w).projection
  visitMap := Equiv.refl _
  source _ := rfl
  target _ := rfl
  label _ := rfl
  next _ := rfl
  dart q := by
    let d := ((system w).cornerDiagram M.gluing).dart q true
    change ((system w).projection (SplitPattern.dartLetter d).1,(SplitPattern.dartLetter d).2) =
      SplitPattern.dartLetter ((system w).dartProjection d)
    cases d <;> rfl
  phase _ := rfl

theorem sourcePeripheral_degree (t : Tag w) :
    Nat.card {v : M.sourcePeripheral.V // t ∈ M.sourcePeripheral.used v} = M.degree :=
  (M.peripheralProjection.phase_count t).trans (M.middlePeripheral_degree t)

/-- A vertex of the source graph can be named by an actual position
of the peripheral multicycle, as needed to lift attachments. -/
theorem sourcePeripheral_has_visit (v : M.sourcePeripheral.V) :
    ∃ q : M.sourcePeripheral.Visit, M.sourcePeripheral.vertex q = v := by
  change (system w).V M.count at v
  obtain ⟨v,c⟩ := v
  let p := (system w).core v.1
  obtain ⟨a,at_c⟩ := Quot.mk_surjective (r := p.rel) c
  let t := a.val.1
  let read : t ∈ p.val.1 := a.property.1
  let q : (system w).Corner M.count := ⟨t,⟨v,read⟩⟩
  have turn : p.atTurn t read a.val.2 = a := Subtype.ext a.property.2
  have on_turn (b : Bool) : p.site (p.atTurn t read true) = p.site (p.atTurn t read b) := by
    cases b
    · exact p.turn_site t read
    · rfl
  have at_v : (system w).cornerSite q = ⟨v,c⟩ := congrArg (Sigma.mk v)
    (((on_turn a.val.2).trans (congrArg p.site turn)).trans at_c)
  exact ⟨q,(M.source_start q).trans at_v⟩

end WellNestedWordProblem.GraphPair.Whitehead.Realization

#print axioms WellNestedWordProblem.GraphPair.Whitehead.Realization.peripheralProjection
#print axioms WellNestedWordProblem.GraphPair.Whitehead.Realization.sourcePeripheral_degree
#print axioms WellNestedWordProblem.GraphPair.Whitehead.Realization.sourcePeripheral_has_visit

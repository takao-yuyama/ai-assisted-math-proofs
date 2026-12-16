import WellNestedWordProblem.RelativeSurfaceMaps.CircuitPhases
import WellNestedWordProblem.RelativeSurfaceMaps.AttachmentQuotient
import WellNestedWordProblem.RelativeSurfaceMaps.VisitCover

/-! Translate the peripheral tags on a Schreier core back to the tags
of the ambient marked graph. The preimages of an old visit are exactly
the visits to the corresponding physical edge position. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.CircuitMarking

open WellNestedWordProblem.GraphPair WellNestedWordProblem.GraphPair.Whitehead
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E J : Type} {w : Multiword I E} {G : PeripheralGraph w}
variable (mark : CircuitMarking G J)

theorem tagVisit_prev (a : Tag mark.word) :
    mark.tagVisit ((cyclicNext mark.word).symm a) = G.next.symm (mark.tagVisit a) := by
  apply G.next.injective
  rw [← mark.tagVisit_next,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

theorem tagVisit_flag (f : WellNestedWordProblem.GraphPair.Flag (Tag mark.word)) :
    G.flagDart (mark.tagVisit f.1,f.2) =
      turnGerm (cyclicNext mark.word) (cyclicDir mark.word) f := by
  rcases f with ⟨a,b⟩
  cases b
  · change flip (G.dart (G.next.symm (mark.tagVisit a))) = opposite (cyclicDir mark.word ((cyclicNext mark.word).symm a))
    exact congrArg WellNestedWordProblem.SurfaceGraph.Polygon.flip
      ((congrArg G.dart (mark.tagVisit_prev a).symm).trans (mark.tagVisit_dart ((cyclicNext mark.word).symm a)))
  · exact mark.tagVisit_dart a

variable (H : PeripheralGraph mark.word) (loc : H.V → G.V)
variable (site : ∀ s, loc (H.vertex s) = G.vertex (mark.tagVisit (H.phase s)))

/-- Use the original peripheral labels and phases on the same finite
graph. Distinct visits at a given new vertex remain separated because
their old visits lie at a single old vertex. -/
def rephase : PeripheralGraph w where
  V := H.V
  E' := H.E'
  Visit := H.Visit
  src := H.src
  dst := H.dst
  label := G.label ∘ H.label
  next := H.next
  dart := H.dart
  phase s := G.phase (mark.tagVisit (H.phase s))
  step := H.step
  phase_next s := by
    rw [H.phase_next,mark.tagVisit_next,G.phase_next]
  dart_label s := calc
    _ = G.dartLabel (H.label (H.dart s).1,(H.dart s).2) := rfl
    _ = G.dartLabel (cyclicDir mark.word (H.phase s)) := congrArg G.dartLabel (H.dart_label s)
    _ = G.dartLabel (G.dart (mark.tagVisit (H.phase s))) := congrArg G.dartLabel (mark.tagVisit_dart _).symm
    _ = _ := G.dart_label _
  separated := by
    intro s u h phase
    have hit : G.vertex (mark.tagVisit (H.phase s)) = G.vertex (mark.tagVisit (H.phase u)) :=
      ((site s).symm.trans (congrArg loc h)).trans (site u)
    exact H.separated h (mark.tagVisit.injective (G.separated hit phase))

theorem rephase_defect : (mark.rephase H loc site).eulerDefect = H.eulerDefect := rfl

/-- A uniform count of occupied vertices in the core, by physical old
phase, supplies a cover of the original peripheral multicycle. -/
noncomputable def rephaseCover [Fintype J] (d : ℕ)
    (count : ∀ a : Tag mark.word, Nat.card {v : H.V // a ∈ H.used v} = d) :
    VisitCover (mark.rephase H loc site) G d where
  vertexMap := loc
  visitMap s := mark.tagVisit (H.phase s)
  fiber x := by
    let a := mark.tagVisit.symm x
    let e := Projection.visitVertices H a
    let _ : Finite {s : H.Visit // H.phase s = a} := Finite.of_equiv _ e.symm
    have size : Nat.card (Fin d) = Nat.card {s : H.Visit // H.phase s = a} := by
      rw [Nat.card_fin,Nat.card_congr e,count]
    exact ((Finite.card_eq.mp size).some).trans (Equiv.subtypeEquivRight (fun s =>
      ⟨fun h => (congrArg mark.tagVisit h).trans (mark.tagVisit.apply_symm_apply x),
        fun h => mark.tagVisit.injective (h.trans (mark.tagVisit.apply_symm_apply x).symm)⟩))
  next s := (congrArg mark.tagVisit (H.phase_next s)).trans (mark.tagVisit_next (H.phase s))
  site := site
  phase _ := rfl

private theorem old_flag_dart (f : WellNestedWordProblem.GraphPair.Flag H.Visit) :
    (H.label (H.flagDart f).1,(H.flagDart f).2) = G.flagDart (mark.tagVisit (H.phase f.1),f.2) :=
  (H.flag_label f).trans (mark.tagVisit_flag (H.phase f.1,f.2)).symm

include site in
/-- The image of each physical edge read by a circuit has the correct
endpoint in the original graph, for either sign. -/
theorem rephase_edge_end (a : H.ReadEdges) (b : Bool) :
    loc (initialEnd H.src H.dst (a.val,b)) = initialEnd G.src G.dst (H.label a.val,b) := by
  obtain ⟨f,at_,hit⟩ := (H.oriented a b).property
  let f' : WellNestedWordProblem.GraphPair.Flag G.Visit := (mark.tagVisit (H.phase f.1),f.2)
  have reads : G.flagDart f' = (H.label a.val,b) :=
    (mark.old_flag_dart H f).symm.trans (congrArg (fun p : Lit H.E' => (H.label p.1,p.2)) hit)
  exact ((congrArg loc at_.symm).trans (site f.1)).trans
    ((G.flag_origin f').symm.trans (congrArg (initialEnd G.src G.dst) reads))

end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.CircuitMarking

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.CircuitMarking.rephaseCover
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.CircuitMarking.rephase_edge_end

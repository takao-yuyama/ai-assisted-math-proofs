import WellNestedWordProblem.RelativeSurfaceMaps.PeripheralProjection
import Mathlib.SetTheory.Cardinal.NatCard

/-! The graph move at a separated Whitehead star. One geometric edge
and one vertex are duplicated, and the two flags of each turn are
transported together. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

open WellNestedWordProblem.GraphPair WellNestedWordProblem.GraphPair.Whitehead
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E : Type} {w : Multiword I E} {G : PeripheralGraph w}

abbrev splitSite (G : PeripheralGraph w) (a : Lit G.E') := initialEnd G.src G.dst a

/-- Away from the dart being split, the two ends of each incident turn
at the selected vertex have the same colour. -/
structure TurnPartition (G : PeripheralGraph w) (a : Lit G.E') where
  side : Lit G.E' → Bool
  agrees : ∀ s, G.vertex s = G.splitSite a →
    G.flagDart (s,true) ≠ a → G.flagDart (s,false) ≠ a →
    side (G.flagDart (s,true)) = side (G.flagDart (s,false))

namespace TurnPartition

variable {a : Lit G.E'} (C : TurnPartition G a)

def turnMate (f : WellNestedWordProblem.GraphPair.Flag G.Visit) : WellNestedWordProblem.GraphPair.Flag G.Visit := (f.1,!f.2)

noncomputable def anchor (a : Lit G.E') (f : WellNestedWordProblem.GraphPair.Flag G.Visit) : WellNestedWordProblem.GraphPair.Flag G.Visit :=
  if (G.flagDart f).2 = a.2 then f else cross G.next f

theorem anchor_cross (a : Lit G.E') (f : WellNestedWordProblem.GraphPair.Flag G.Visit) :
    anchor a (cross G.next f) = anchor a f := by
  have sign : (G.flagDart (cross G.next f)).2 = !(G.flagDart f).2 :=
    congrArg Prod.snd (G.flag_cross f)
  cases first : (G.flagDart f).2 <;> cases second : a.2 <;>
    simp [anchor,sign,first,second,WellNestedWordProblem.GraphPair.cross_cross]

noncomputable def copyColor (f : WellNestedWordProblem.GraphPair.Flag G.Visit) : Bool :=
  C.side (G.flagDart (turnMate (anchor a f)))

theorem copyColor_cross (f : WellNestedWordProblem.GraphPair.Flag G.Visit) :
    C.copyColor (cross G.next f) = C.copyColor f := by
  unfold copyColor
  rw [anchor_cross]

theorem copyColor_at (f : WellNestedWordProblem.GraphPair.Flag G.Visit) (eq : G.flagDart f = a) :
    C.copyColor f = C.side (G.flagDart (turnMate f)) := by
  simp [copyColor,anchor,eq]

noncomputable def turnColor (f : WellNestedWordProblem.GraphPair.Flag G.Visit) : Bool := by
  classical
  exact if G.flagDart f = a then C.side (G.flagDart (turnMate f)) else C.side (G.flagDart f)

theorem turnColor_agrees (s : G.Visit) (site : G.vertex s = G.splitSite a) :
    C.turnColor (s,true) = C.turnColor (s,false) := by
  by_cases starting : G.flagDart (s,true) = a <;> by_cases ending : G.flagDart (s,false) = a
  · simp [turnColor,turnMate,starting,ending]
  · simp [turnColor,turnMate,starting,ending]
  · simp [turnColor,turnMate,starting,ending]
  · simpa [turnColor,starting,ending] using C.agrees s site starting ending

/-- The old member of each split fibre is `some`, and `none` is the
extra copy of the chosen edge or vertex. -/
def forgetEdge (a : Lit G.E') (e : Option G.E') := e.getD a.1

def forgetVertex (a : Lit G.E') (v : Option G.V) := v.getD (G.splitSite a)

def forgetDart (a : Lit G.E') (d : Lit (Option G.E')) : Lit G.E' :=
  (forgetEdge a d.1,d.2)

noncomputable def liftFlag (f : WellNestedWordProblem.GraphPair.Flag G.Visit) : Lit (Option G.E') := by
  classical
  let d := G.flagDart f
  exact (if d.1 = a.1 ∧ C.copyColor f = true then none else some d.1, d.2)

theorem forget_liftFlag (f : WellNestedWordProblem.GraphPair.Flag G.Visit) :
    forgetDart a (C.liftFlag f) = G.flagDart f := by
  classical
  change (forgetEdge a (if (G.flagDart f).1 = a.1 ∧ C.copyColor f = true then
    none else some (G.flagDart f).1), (G.flagDart f).2) = G.flagDart f
  split
  · rename_i h
    exact Prod.ext h.1.symm rfl
  · exact Prod.eta _

theorem liftFlag_cross (f : WellNestedWordProblem.GraphPair.Flag G.Visit) :
    C.liftFlag (cross G.next f) = flip (C.liftFlag f) := by
  classical
  simp [liftFlag, G.flag_cross, WellNestedWordProblem.SurfaceGraph.Polygon.flip, C.copyColor_cross]

theorem lifted_copy (f : WellNestedWordProblem.GraphPair.Flag G.Visit) (h : (G.flagDart f).1 = a.1) :
    (C.liftFlag f).1.isNone = C.copyColor f := by
  classical
  cases color : C.copyColor f <;> simp [liftFlag,h,color]

/-- The opposite end of the duplicated edge is assigned by its old
dart and so is shared by the two copies, including for a loop. -/
noncomputable def vertexAt (d : Lit (Option G.E')) : Option G.V := by
  classical
  let prev := forgetDart a d
  let v := initialEnd G.src G.dst prev
  exact if v = G.splitSite a ∧ (if prev = a then d.1.isNone else C.side prev) = true
    then none else some v

theorem forget_vertexAt (d : Lit (Option G.E')) :
    forgetVertex a (C.vertexAt d) = initialEnd G.src G.dst (forgetDart a d) := by
  classical
  unfold vertexAt
  dsimp only
  by_cases extra : initialEnd G.src G.dst (forgetDart a d) = G.splitSite a ∧
      (if forgetDart a d = a then d.1.isNone else C.side (forgetDart a d)) = true
  · rw [ite_eq_left extra]
    exact extra.1.symm
  · simpa only [ite_eq_right extra] using
      (show forgetVertex a (some (initialEnd G.src G.dst (forgetDart a d))) =
        initialEnd G.src G.dst (forgetDart a d) from rfl)

open Classical in
theorem flag_vertexAt (f : WellNestedWordProblem.GraphPair.Flag G.Visit) :
    C.vertexAt (C.liftFlag f) =
      if G.vertex f.1 = G.splitSite a ∧ C.turnColor f = true then none else some (G.vertex f.1) := by
  classical
  unfold vertexAt
  dsimp only
  rw [C.forget_liftFlag,G.flag_origin]
  by_cases h : G.flagDart f = a
  · simp [turnColor,h,C.lifted_copy f (congrArg Prod.fst h),C.copyColor_at f h]
  · simp [turnColor,h]

theorem coincide (s : G.Visit) :
    C.vertexAt (C.liftFlag (s,true)) = C.vertexAt (C.liftFlag (s,false)) := by
  rw [C.flag_vertexAt,C.flag_vertexAt]
  by_cases site : G.vertex s = G.splitSite a
  · rw [C.turnColor_agrees s site]
  · simp [site]

noncomputable def source (e : Option G.E') := C.vertexAt (e,true)

noncomputable def target (e : Option G.E') := C.vertexAt (e,false)

theorem initialEnd_at (d : Lit (Option G.E')) :
    initialEnd C.source C.target d = C.vertexAt d := by
  rcases d with ⟨e,b⟩
  cases b <;> rfl

noncomputable def graph : PeripheralGraph w where
  V := Option G.V
  E' := Option G.E'
  Visit := G.Visit
  src := C.source
  dst := C.target
  label := fun e => G.label (forgetEdge a e)
  next := G.next
  dart s := C.liftFlag (s,true)
  phase := G.phase
  step s := by
    rw [C.initialEnd_at,C.initialEnd_at, ← C.liftFlag_cross]
    exact (C.coincide (G.next s)).symm
  phase_next := G.phase_next
  dart_label s := (congrArg G.dartLabel (C.forget_liftFlag (s,true))).trans (G.dart_label s)
  separated := by
    intro s t site phase
    rw [C.initialEnd_at,C.initialEnd_at] at site
    apply G.separated _ phase
    have old := congrArg (forgetVertex a) site
    simpa only [C.forget_vertexAt,C.forget_liftFlag,flagDart] using old

noncomputable def projection : Projection C.graph G where
  vertexMap := forgetVertex a
  edgeMap := forgetEdge a
  visitMap := Equiv.refl _
  source e := C.forget_vertexAt (e,true)
  target e := C.forget_vertexAt (e,false)
  label _ := rfl
  next _ := rfl
  dart s := C.forget_liftFlag (s,true)
  phase _ := rfl

theorem graph_flag (f : WellNestedWordProblem.GraphPair.Flag G.Visit) :
    C.graph.flagDart f = C.liftFlag f := by
  rcases f with ⟨s,b⟩
  cases b
  · change flip (C.liftFlag (G.next.symm s,true)) = C.liftFlag (s,false)
    rw [← C.liftFlag_cross]
    change C.liftFlag (G.next (G.next.symm s),false) = _
    rw [Equiv.apply_symm_apply]
  · rfl

/-- The two copies have separate ends over the chosen vertex and an
identical end over the opposite dart. -/
theorem fold_ends :
    initialEnd C.graph.src C.graph.dst (none,a.2) = none ∧
    initialEnd C.graph.src C.graph.dst (some a.1,a.2) = some (G.splitSite a) ∧
    initialEnd C.graph.src C.graph.dst (none,!a.2) =
      initialEnd C.graph.src C.graph.dst (some a.1,!a.2) := by
  classical
  change initialEnd C.source C.target (none,a.2) = none ∧
    initialEnd C.source C.target (some a.1,a.2) = some (G.splitSite a) ∧
    initialEnd C.source C.target (none,!a.2) = initialEnd C.source C.target (some a.1,!a.2)
  simp [C.initialEnd_at,vertexAt,forgetDart,forgetEdge,show (a.1,!a.2) ≠ a from different a]

theorem graph_edge_card : Nat.card C.graph.E' = Nat.card G.E' + 1 := Finite.card_option

theorem graph_vertex_card : Nat.card C.graph.V = Nat.card G.V + 1 := Finite.card_option

theorem graph_defect :
    (Nat.card C.graph.E' : ℤ) - Nat.card C.graph.V = (Nat.card G.E' : ℤ) - Nat.card G.V := by
  rw [C.graph_edge_card,C.graph_vertex_card]
  push_cast
  omega

end TurnPartition
end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.TurnPartition.projection
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.TurnPartition.fold_ends
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.TurnPartition.graph_defect

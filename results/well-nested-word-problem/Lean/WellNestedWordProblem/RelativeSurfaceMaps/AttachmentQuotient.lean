import WellNestedWordProblem.RelativeSurfaceMaps.AttachmentForest
import WellNestedWordProblem.RelativeSurfaceMaps.PeripheralProjection

/-! Identify the attachment endpoints in the physical graph. A quotient
vertex is represented by its terminal point. Edges and peripheral visits
are unchanged by the vertex identifications. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps

namespace PeripheralGraph

variable {I E : Type} {w : WellNestedWordProblem.GraphPair.Whitehead.Multiword I E}

/-- The negative Euler characteristic of a finite peripheral graph. -/
noncomputable def eulerDefect (G : PeripheralGraph w) : ℤ := (Nat.card G.E' : ℤ) - Nat.card G.V

end PeripheralGraph

namespace AttachmentForest

open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {X V Y : Type} (A : AttachmentForest X V)

theorem map_eq_of_terminal_eq (p : V → Y)
    (agrees : ∀ e, p (A.child e) = p (A.parent e)) {u v : V}
    (same : A.terminal u = A.terminal v) : p u = p v := by
  let f : Quot A.Rel → Y := Quot.lift p (by rintro _ _ ⟨e,rfl,rfl⟩; exact agrees e)
  have eq : Quot.mk A.Rel u = Quot.mk A.Rel v :=
    ((A.terminal_quot u).symm.trans (congrArg (fun r : A.Root => Quot.mk A.Rel r.val) same)).trans
      (A.terminal_quot v)
  exact congrArg f eq

theorem map_terminal (p : V → Y) (agrees : ∀ e, p (A.child e) = p (A.parent e))
    (u : V) : p (A.terminal u).val = p u :=
  A.map_eq_of_terminal_eq p agrees (A.terminal_root (A.terminal u))

variable {I E : Type} {w : Multiword I E} {G : PeripheralGraph w}
variable (B : AttachmentForest X G.V)

/-- No two distinct visits with the same target turn become based at
one vertex of the attaching quotient. -/
def SeparatesVisits : Prop :=
  ∀ {s t : G.Visit}, B.terminal (G.vertex s) = B.terminal (G.vertex t) → G.phase s = G.phase t → s = t

private theorem wedgeEnd (d : Lit G.E') :
    initialEnd (B.terminal ∘ G.src) (B.terminal ∘ G.dst) d =
      B.terminal (initialEnd G.src G.dst d) := by
  rcases d with ⟨e,b⟩
  cases b <;> rfl

/-- The graph after identifying the specified attachment points. -/
noncomputable def wedge (sep : B.SeparatesVisits (G := G)) : PeripheralGraph w where
  V := B.Root
  E' := G.E'
  Visit := G.Visit
  src := B.terminal ∘ G.src
  dst := B.terminal ∘ G.dst
  label := G.label
  next := G.next
  dart := G.dart
  phase := G.phase
  step s := ((B.wedgeEnd (flip (G.dart s))).trans (congrArg B.terminal (G.step s))).trans
    (B.wedgeEnd (G.dart (G.next s))).symm
  phase_next := G.phase_next
  dart_label := G.dart_label
  separated := fun h p => sep (((B.wedgeEnd _).symm.trans h).trans (B.wedgeEnd _)) p

theorem wedge_vertex (sep : B.SeparatesVisits (G := G)) (s : G.Visit) :
    (B.wedge sep).vertex s = B.terminal (G.vertex s) := B.wedgeEnd (G.dart s)

noncomputable def wedgeProjection (sep : B.SeparatesVisits (G := G)) :
    PeripheralGraph.Projection G (B.wedge sep) where
  vertexMap := B.terminal
  edgeMap := id
  visitMap := Equiv.refl _
  source _ := rfl
  target _ := rfl
  label _ := rfl
  next _ := rfl
  dart _ := Prod.eta _
  phase _ := rfl

theorem wedge_defect (sep : B.SeparatesVisits (G := G)) :
    (B.wedge sep).eulerDefect = G.eulerDefect + Nat.card X := by
  have count : (Nat.card B.Root : ℤ) + Nat.card X = Nat.card G.V := by
    exact_mod_cast B.card_root_add
  change (Nat.card G.E' : ℤ) - Nat.card B.Root =
    (Nat.card G.E' : ℤ) - Nat.card G.V + Nat.card X
  omega

end AttachmentForest
end WellNestedWordProblem.RelativeSurfaceMaps

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.AttachmentForest.wedgeProjection
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.AttachmentForest.wedge_defect

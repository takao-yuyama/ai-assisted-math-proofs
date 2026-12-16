import WellNestedWordProblem.RelativeSurfaceMaps.MarkedAttachmentLift
import WellNestedWordProblem.RelativeSurfaceMaps.AttachmentQuotient

/-! When the original vertices were identified in a marked graph,
the matching of their lifted positions gives a well-defined marked
quotient. Its boundary degree and Euler characteristic can be read
before any folding. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.AttachmentForest.Lift

open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

variable {I E X : Type} {w : Multiword I E} {H G Q : PeripheralGraph w} {d : ℕ}
variable {A : AttachmentForest X G.V}
variable (L : A.Lift H.V d) (C : VisitCover H G d) (P : Projection G Q)
variable (located : L.vertexMap = C.vertexMap)
variable (joins : ∀ e, P.vertexMap (A.child e) = P.vertexMap (A.parent e))

include joins in
private theorem join_here (e : X × Fin d) :
    P.vertexMap (L.vertexMap (L.forest.child e)) =
      P.vertexMap (L.vertexMap (L.forest.parent e)) :=
  ((congrArg P.vertexMap (L.child_projects e.1 e.2)).trans (joins e.1)).trans
    (congrArg P.vertexMap (L.parent_projects e.1 e.2)).symm

include located in
private theorem projected_site (s : H.Visit) :
    P.vertexMap (L.vertexMap (H.vertex s)) = Q.vertex (P.visitMap (C.visitMap s)) := by
  rw [located,C.site,P.vertex]

include located joins in
/-- Distinct phases at a vertex remain distinguishable after each
prescribed lifted attachment. -/
theorem separatesVisits : L.forest.SeparatesVisits (G := H) := by
  intro s t glued phase
  have vertexEq := L.forest.map_eq_of_terminal_eq (P.vertexMap ∘ L.vertexMap) (L.join_here P joins) glued
  have at_s := L.projected_site C P located s
  have at_t := L.projected_site C P located t
  have phase_s := (P.phase (C.visitMap s)).trans (C.phase s)
  have phase_t := (P.phase (C.visitMap t)).trans (C.phase t)
  have visitEq := P.visitMap.injective (Q.separated
    ((at_s.symm.trans vertexEq).trans at_t) ((phase_s.trans phase).trans phase_t.symm))
  have sameSite : L.vertexMap (H.vertex s) = L.vertexMap (H.vertex t) := by
    rw [located,C.site,C.site,visitEq]
  exact H.separated (L.eq_of_terminal_and_site _ _ sameSite glued) phase

/-- The actual attachment quotient of the lifted marked graph. -/
noncomputable def liftedWedge : PeripheralGraph w :=
  L.forest.wedge (L.separatesVisits C P located joins)

noncomputable def liftedWedgeProjection : Projection H (L.liftedWedge C P located joins) :=
  L.forest.wedgeProjection (L.separatesVisits C P located joins)

/-- The lifted attachment quotient retains the degree over the original
marked graph. Its visits are the visits of the unglued lifted pieces. -/
def liftedWedgeCover : VisitCover (L.liftedWedge C P located joins) Q d where
  vertexMap v := P.vertexMap (L.vertexMap v.val)
  visitMap s := P.visitMap (C.visitMap s)
  fiber t := (C.fiber (P.visitMap.symm t)).trans (Equiv.subtypeEquivRight (fun s => by
    constructor
    · intro h
      exact (congrArg P.visitMap h).trans (P.visitMap.apply_symm_apply t)
    · intro h
      exact P.visitMap.injective (h.trans (P.visitMap.apply_symm_apply t).symm)))
  next s := (congrArg P.visitMap (C.next s)).trans (P.next (C.visitMap s))
  site s := by
    have origin : (L.liftedWedge C P located joins).vertex s = L.forest.terminal (H.vertex s) :=
      L.forest.wedge_vertex (L.separatesVisits C P located joins) s
    rw [origin]
    exact (L.forest.map_terminal (P.vertexMap ∘ L.vertexMap) (L.join_here P joins) (H.vertex s)).trans
      (L.projected_site C P located s)
  phase s := (P.phase (C.visitMap s)).trans (C.phase s)

theorem liftedWedge_defect :
    (L.liftedWedge C P located joins).eulerDefect = H.eulerDefect + (Nat.card X : ℤ) * d := by
  rw [liftedWedge,L.forest.wedge_defect,Nat.card_prod,Nat.card_fin,Nat.cast_mul]

/-- If the original wedge has its exact attachment count, a strict
improvement of the disjoint pieces gives a strict improvement after
taking the lifted attaching quotient. -/
theorem liftedWedge_strict
    (base_defect : Q.eulerDefect = G.eulerDefect + Nat.card X)
    (improved : (d : ℤ) * G.eulerDefect < H.eulerDefect) :
    (d : ℤ) * Q.eulerDefect < (L.liftedWedge C P located joins).eulerDefect := by
  rw [base_defect,L.liftedWedge_defect C P located joins,mul_add,mul_comm (d : ℤ) (Nat.card X : ℤ)]
  omega

end WellNestedWordProblem.RelativeSurfaceMaps.AttachmentForest.Lift

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.AttachmentForest.Lift.separatesVisits
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.AttachmentForest.Lift.liftedWedgeCover
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.AttachmentForest.Lift.liftedWedge_strict

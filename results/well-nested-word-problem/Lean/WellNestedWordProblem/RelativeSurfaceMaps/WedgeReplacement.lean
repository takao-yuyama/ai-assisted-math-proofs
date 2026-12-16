import WellNestedWordProblem.RelativeSurfaceMaps.DisjointVisitCovers
import WellNestedWordProblem.RelativeSurfaceMaps.LiftedAttachmentQuotient

/-! Replace one part of an original wedge and take copies of its other
part. Gluing the lifted endpoints gives a new graph with the required
boundary degree and a strict negative Euler improvement. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.AttachmentForest

open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

variable {I E X : Type} {w : Multiword I E}
variable {G Q : PeripheralGraph w} (A : AttachmentForest X G.V)

/-- Reconstruct the original wedge count from its actual projection.
The vertex fibres are exactly the prescribed attachment classes. -/
theorem originalWedge_defect (P : Projection G Q)
    (vertices : Function.Surjective P.vertexMap)
    (fibres : ∀ u v, P.vertexMap u = P.vertexMap v ↔ A.terminal u = A.terminal v)
    (edges : Function.Bijective P.edgeMap) :
    Q.eulerDefect = G.eulerDefect + Nat.card X := by
  let rootToVertex (r : A.Root) : Q.V := P.vertexMap r.val
  let rootEquiv : A.Root ≃ Q.V := Equiv.ofBijective rootToVertex ⟨by
    intro r s same
    exact ((A.terminal_root r).symm.trans ((fibres r.val s.val).mp same)).trans (A.terminal_root s),
    by
      intro y
      obtain ⟨v,rfl⟩ := vertices y
      refine ⟨A.terminal v,?_⟩
      exact (fibres (A.terminal v).val v).mpr (A.terminal_root (A.terminal v))⟩
  have vertexCount := Nat.card_congr rootEquiv.symm
  have edgeCount := Nat.card_congr (Equiv.ofBijective P.edgeMap edges).symm
  have count : (Nat.card A.Root : ℤ) + Nat.card X = Nat.card G.V := by
    exact_mod_cast A.card_root_add
  change (Nat.card Q.E' : ℤ) - Nat.card Q.V = (Nat.card G.E' : ℤ) - Nat.card G.V + Nat.card X
  rw [vertexCount,edgeCount]
  omega

variable {G₁ G₂ H₁ : PeripheralGraph w} {d : ℕ}

/-- Carry out the vertex-identification part of the strict replacement
in an original wedge. The marked cover of the replaced part and the
unchanged copies produce a marked cover of the old wedge, together
with the exact strict improvement before folding. -/
theorem replace_component (C : VisitCover H₁ G₁ d)
    (F : AttachmentForest X (G₁.disjointSum G₂).V)
    (P : Projection (G₁.disjointSum G₂) Q)
    (vertices : Function.Surjective P.vertexMap)
    (fibres : ∀ u v, P.vertexMap u = P.vertexMap v ↔ F.terminal u = F.terminal v)
    (edges : Function.Bijective P.edgeMap)
    (visited : ∀ v : (G₁.disjointSum G₂).V,
      ∃ t : (G₁.disjointSum G₂).Visit, (G₁.disjointSum G₂).vertex t = v)
    (improvement : (d : ℤ) * G₁.eulerDefect < H₁.eulerDefect) :
    ∃ W : PeripheralGraph w,
      ∃ (_ : Projection (H₁.disjointSum (G₂.copies d)) W) (_ : VisitCover W Q d),
        W.eulerDefect = H₁.eulerDefect + (d : ℤ) * G₂.eulerDefect + (Nat.card X : ℤ) * d ∧
        (d : ℤ) * Q.eulerDefect < W.eulerDefect := by
  let cover := C.disjointSum (copiesCover G₂ d)
  let lift := cover.liftVisitedAttachments F visited
  have located : lift.vertexMap = cover.vertexMap := rfl
  have joins (e : X) : P.vertexMap (F.child e) = P.vertexMap (F.parent e) :=
    (fibres _ _).mpr (F.terminal_child e)
  have base := F.originalWedge_defect P vertices fibres edges
  have improved : (d : ℤ) * (G₁.disjointSum G₂).eulerDefect <
      (H₁.disjointSum (G₂.copies d)).eulerDefect := by
    rw [disjointSum_defect,disjointSum_defect,copies_defect,mul_add]
    omega
  have count := lift.liftedWedge_defect cover P located joins
  rw [disjointSum_defect,copies_defect] at count
  exact ⟨_,lift.liftedWedgeProjection cover P located joins,lift.liftedWedgeCover cover P located joins,
    count,lift.liftedWedge_strict cover P located joins base improved⟩

end WellNestedWordProblem.RelativeSurfaceMaps.AttachmentForest

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.AttachmentForest.originalWedge_defect
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.AttachmentForest.replace_component

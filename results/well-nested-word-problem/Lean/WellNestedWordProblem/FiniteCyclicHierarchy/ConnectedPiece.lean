import WellNestedWordProblem.FiniteCyclicHierarchy.Complex

/-! Restriction to a connected component preserves exactness. -/

namespace WellNestedWordProblem.FiniteCyclicHierarchy.Complex

open SimpleGraph
variable {V : Type} (X : Complex V) (c : X.graph.ConnectedComponent)

def connectedPiece : Complex c.supp where
  graph := c.toSimpleGraph
  face x y z := X.face x.val y.val z.val
  rotate := X.rotate
  swap := X.swap
  side := X.side

theorem connectedPiece_connected : (X.connectedPiece c).graph.Connected :=
  c.connected_toSimpleGraph

theorem connectedPiece_exact (exactness : X.Exact) : (X.connectedPiece c).Exact := by
  classical
  intro w closed
  let value (x y : V) :=
    if h : x ∈ c.supp ∧ y ∈ c.supp then w.value ⟨x, h.1⟩ ⟨y, h.2⟩ else 0
  let u : Cochain V := ⟨value, by
    intro x y
    by_cases hx : x ∈ c.supp <;> by_cases hy : y ∈ c.supp <;> simp [value, hx, hy, w.symm, -ConnectedComponent.mem_supp_iff],
    by intro x; by_cases h : x ∈ c.supp <;> simp [value, h, w.diag, -ConnectedComponent.mem_supp_iff]⟩
  have uClosed : X.Closed u := by
    intro x y z f
    have xy := c.mem_supp_congr_adj (X.side f)
    have xz := c.mem_supp_congr_adj (X.side (X.rotate (X.rotate f))).symm
    by_cases hx : x ∈ c.supp
    · have hy := xy.mp hx
      have hz := xz.mp hx
      have localFace : (X.connectedPiece c).face ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ := f
      simpa only [u, value, hx, hy, hz, and_self, dite_true] using closed localFace
    · simp [u, value, hx, xy.not.mp hx, xz.not.mp hx, -ConnectedComponent.mem_supp_iff]
  obtain ⟨f, hf⟩ := exactness u uClosed
  refine ⟨fun x => f x.val, fun {x y} adj => ?_⟩
  have original : X.graph.Adj x.val y.val := adj
  simpa [u, value, x.property, y.property, -ConnectedComponent.mem_supp_iff] using hf original

end WellNestedWordProblem.FiniteCyclicHierarchy.Complex

#print axioms WellNestedWordProblem.FiniteCyclicHierarchy.Complex.connectedPiece_exact

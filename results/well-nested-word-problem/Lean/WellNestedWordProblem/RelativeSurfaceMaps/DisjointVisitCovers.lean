import WellNestedWordProblem.RelativeSurfaceMaps.VisitCover
import WellNestedWordProblem.RelativeSurfaceMaps.AttachmentQuotient

/-! An untouched part of the diagram keeps all its copies. A covering
of the replaced part and the copies of the untouched part together
cover the disjoint union before attachments are made. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E : Type} {w : Multiword I E} (G H : PeripheralGraph w)

private theorem inl_end (d : Lit G.E') :
    initialEnd (Sum.map G.src H.src) (Sum.map G.dst H.dst) (Sum.inl d.1,d.2) =
      Sum.inl (initialEnd G.src G.dst d) := by
  rcases d with ⟨e,b⟩
  cases b <;> rfl

private theorem inr_end (d : Lit H.E') :
    initialEnd (Sum.map G.src H.src) (Sum.map G.dst H.dst) (Sum.inr d.1,d.2) =
      Sum.inr (initialEnd H.src H.dst d) := by
  rcases d with ⟨e,b⟩
  cases b <;> rfl

/-- Disjoint union of the two finite marked graphs. -/
def disjointSum : PeripheralGraph w where
  V := G.V ⊕ H.V
  E' := G.E' ⊕ H.E'
  Visit := G.Visit ⊕ H.Visit
  src := Sum.map G.src H.src
  dst := Sum.map G.dst H.dst
  label := Sum.elim G.label H.label
  next := G.next.sumCongr H.next
  dart := Sum.elim (fun s => (Sum.inl (G.dart s).1,(G.dart s).2))
    (fun t => (Sum.inr (H.dart t).1,(H.dart t).2))
  phase := Sum.elim G.phase H.phase
  step := by
    rintro (s|t)
    · exact ((inl_end G H (flip (G.dart s))).trans (congrArg Sum.inl (G.step s))).trans
        (inl_end G H (G.dart (G.next s))).symm
    · exact ((inr_end G H (flip (H.dart t))).trans (congrArg Sum.inr (H.step t))).trans
        (inr_end G H (H.dart (H.next t))).symm
  phase_next := by rintro (s|t); exact G.phase_next s; exact H.phase_next t
  dart_label := by rintro (s|t); exact G.dart_label s; exact H.dart_label t
  separated := by
    rintro (s|s) (t|t) eq phase
    · have h := ((inl_end G H (G.dart s)).symm.trans eq).trans (inl_end G H (G.dart t))
      exact congrArg Sum.inl (G.separated (Sum.inl.inj h) phase)
    · have h := ((inl_end G H (G.dart s)).symm.trans eq).trans (inr_end G H (H.dart t))
      cases h
    · have h := ((inr_end G H (H.dart s)).symm.trans eq).trans (inl_end G H (G.dart t))
      cases h
    · have h := ((inr_end G H (H.dart s)).symm.trans eq).trans (inr_end G H (H.dart t))
      exact congrArg Sum.inr (H.separated (Sum.inr.inj h) phase)

theorem disjointSum_vertex_inl (s : G.Visit) :
    (G.disjointSum H).vertex (.inl s) = .inl (G.vertex s) := inl_end G H _

theorem disjointSum_vertex_inr (s : H.Visit) :
    (G.disjointSum H).vertex (.inr s) = .inr (H.vertex s) := inr_end G H _

theorem disjointSum_defect : (G.disjointSum H).eulerDefect = G.eulerDefect + H.eulerDefect := by
  change (Nat.card (G.E' ⊕ H.E') : ℤ) - Nat.card (G.V ⊕ H.V) =
    ((Nat.card G.E' : ℤ) - Nat.card G.V) + ((Nat.card H.E' : ℤ) - Nat.card H.V)
  rw [Nat.card_sum,Nat.card_sum,Nat.cast_add,Nat.cast_add]
  omega

theorem copies_defect (d : ℕ) : (G.copies d).eulerDefect = (d : ℤ) * G.eulerDefect := by
  change (Nat.card (Fin d × G.E') : ℤ) - Nat.card (Fin d × G.V) =
    (d : ℤ) * ((Nat.card G.E' : ℤ) - Nat.card G.V)
  simp only [Nat.card_prod,Nat.card_fin,Nat.cast_mul,mul_sub]

private def fibreInl {U V U' V' : Type} (f : U → U') (g : V → V') (t : U') :
    {s // f s = t} ≃ {s // Sum.map f g s = Sum.inl t} where
  toFun s := ⟨.inl s.val,congrArg Sum.inl s.property⟩
  invFun := by
    rintro ⟨s|s,hs⟩
    · exact ⟨s,Sum.inl.inj hs⟩
    · cases hs
  left_inv _ := rfl
  right_inv := by
    rintro ⟨s|s,hs⟩
    · rfl
    · cases hs

private def fibreInr {U V U' V' : Type} (f : U → U') (g : V → V') (t : V') :
    {s // g s = t} ≃ {s // Sum.map f g s = Sum.inr t} where
  toFun s := ⟨.inr s.val,congrArg Sum.inr s.property⟩
  invFun := by
    rintro ⟨s|s,hs⟩
    · cases hs
    · exact ⟨s,Sum.inr.inj hs⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨s|s,hs⟩
    · cases hs
    · rfl

namespace VisitCover

variable {G₁ G₂ H₁ H₂ : PeripheralGraph w} {d : ℕ}
variable (C₁ : VisitCover H₁ G₁ d) (C₂ : VisitCover H₂ G₂ d)

def disjointSum : VisitCover (H₁.disjointSum H₂) (G₁.disjointSum G₂) d where
  vertexMap := Sum.map C₁.vertexMap C₂.vertexMap
  visitMap := Sum.map C₁.visitMap C₂.visitMap
  fiber
    | .inl t => (C₁.fiber t).trans (fibreInl C₁.visitMap C₂.visitMap t)
    | .inr t => (C₂.fiber t).trans (fibreInr C₁.visitMap C₂.visitMap t)
  next := by
    rintro (s|t)
    · exact congrArg Sum.inl (C₁.next s)
    · exact congrArg Sum.inr (C₂.next t)
  site := by
    rintro (s|t)
    · rw [disjointSum_vertex_inl]
      change Sum.inl (C₁.vertexMap (H₁.vertex s)) = _
      exact (congrArg Sum.inl (C₁.site s)).trans (disjointSum_vertex_inl G₁ G₂ (C₁.visitMap s)).symm
    · rw [disjointSum_vertex_inr]
      change Sum.inr (C₂.vertexMap (H₂.vertex t)) = _
      exact (congrArg Sum.inr (C₂.site t)).trans (disjointSum_vertex_inr G₁ G₂ (C₂.visitMap t)).symm
  phase := by
    rintro (s|t)
    · exact C₁.phase s
    · exact C₂.phase t

end VisitCover
end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.disjointSum_defect
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.VisitCover.disjointSum

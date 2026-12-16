import WellNestedWordProblem.MalnormalSpecialQuotients.SharedWallsProjection
import WellNestedWordProblem.MalnormalSpecialQuotients.DevelopedMinimalSteps

/-! The positive edges representing common physical walls can be
chosen near one another when the carrier intersection is bounded. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts
noncomputable section

variable {L V : Type} [Finite V] {E : L→L→Prop}
variable (X : Local E V) (o : V)

theorem shared_walls_have_near_origins (C M : ℕ) (hyp : Rips.FourPoint (metric X o) C)
    (ir : ∀ a, ¬E a a) (A B : Set (sites X o)) (nonA : A.Nonempty) (nonB : B.Nonempty)
    (cvA : Convex (metric X o) A) (cvB : Convex (metric X o) B)
    (overlap : OverlapBound (metric X o) A B C M) :
    ∃ p : sites X o, ∀ w : PhysicalWall E, wallCuts w A → wallCuts w B →
      ∃ d : DevelopedEdge X o w.1, d.physicalWall=w ∧ (metric X o).d p d.initial≤2*max C M := by
  let D := metric X o
  let P := projection D A B
  have gateA := convex_sites_gated X o A nonA cvA
  have gateB := convex_sites_gated X o B nonB cvB
  have diam := bounded_projection C M hyp overlap nonA nonB gateA gateB
  obtain ⟨b,hb⟩ := nonB
  obtain ⟨p,hp⟩ := gateA b
  have base : p∈P := ⟨b,hb,hp⟩
  refine ⟨p,?_⟩
  rintro ⟨a,q⟩ hA hB
  obtain ⟨x,hx,signX⟩ := shared_wall_cuts_projection ⟨a,q⟩ (ir a) gateA hA hB false
  obtain ⟨y,hy,signY⟩ := shared_wall_cuts_projection ⟨a,q⟩ (ir a) gateA hA hB true
  obtain ⟨w,read,short,len⟩ := geodesic_word E x.val y.val
  have finish : x.val*eval E w=y.val := by rw [read,mul_inv_cancel_left]
  have apart : physicalSide E a q x.val ≠ physicalSide E a q (x.val*eval E w) := by
    change physicalSide E a q x.val = false at signX
    change physicalSide E a q y.val = true at signY
    rw [finish,signX,signY]
    decide
  obtain ⟨u,s,v,split,wall⟩ := physical_separator_occurs_on_minimal E a q (ir a) short apart
  obtain ⟨d,_,_,origin_,bound⟩ := developed_edge_of_minimal_step X o A cvA x y
    (have ⟨_,_,h⟩ := hx; h.1) (have ⟨_,_,h⟩ := hy; h.1) w finish short a s u v split
  refine ⟨d,congrArg (Sigma.mk a) ((congrArg QuotientGroup.mk origin_).trans wall),?_⟩
  have one := diam p base x hx
  have two := diam x hx y hy
  have three := D.triangle p x d.initial
  change D.d p d.initial≤2*max C M
  change w.length=(metric X o).d x y at len
  have add := Nat.add_le_add one (bound.trans (len.trans_le two))
  exact three.trans (by simpa only [two_mul] using add)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.shared_walls_have_near_origins

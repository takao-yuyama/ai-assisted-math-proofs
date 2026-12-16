import WellNestedWordProblem.RelativeSurfaceMaps.WedgeReplacement
import WellNestedWordProblem.RelativeSurfaceMaps.FoldedLoopReduction

/-! Realize the marked replacement over the original physical graph.
At a glued vertex no original vertex can appear twice, so the
immersion property survives the attaching quotient. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.VisitCover

open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E : Type} {w : Multiword I E} {H G : PeripheralGraph w} {d : ℕ}

/-- An immersion of graphs whose restriction to peripheral positions
is the given cover. -/
structure Immersion (C : VisitCover H G d) where
  edgeMap : H.E' → G.E'
  source : ∀ e, C.vertexMap (H.src e) = G.src (edgeMap e)
  target : ∀ e, C.vertexMap (H.dst e) = G.dst (edgeMap e)
  label : ∀ e, H.label e = G.label (edgeMap e)
  dart : ∀ s, (edgeMap (H.dart s).1,(H.dart s).2) = G.dart (C.visitMap s)
  folded : Folded H.src H.dst edgeMap

namespace Immersion

def copies (G : PeripheralGraph w) (d : ℕ) : (copiesCover G d).Immersion where
  edgeMap := Prod.snd
  source _ := rfl
  target _ := rfl
  label _ := rfl
  dart _ := Prod.eta _
  folded := by
    constructor
    · intro e f lab site
      exact Prod.ext (congrArg (fun v : (G.copies d).V => v.1) site) lab
    · intro e f lab site
      exact Prod.ext (congrArg (fun v : (G.copies d).V => v.1) site) lab

variable {H₁ H₂ G₁ G₂ : PeripheralGraph w} {C₁ : VisitCover H₁ G₁ d} {C₂ : VisitCover H₂ G₂ d}

def disjointSum (D₁ : C₁.Immersion) (D₂ : C₂.Immersion) : (C₁.disjointSum C₂).Immersion where
  edgeMap := Sum.map D₁.edgeMap D₂.edgeMap
  source := by
    rintro (e|e)
    · exact congrArg Sum.inl (D₁.source e)
    · exact congrArg Sum.inr (D₂.source e)
  target := by
    rintro (e|e)
    · exact congrArg Sum.inl (D₁.target e)
    · exact congrArg Sum.inr (D₂.target e)
  label := by
    rintro (e|e)
    · exact D₁.label e
    · exact D₂.label e
  dart := by
    rintro (s|s)
    · exact congrArg (fun d : G₁.E' × Bool => (Sum.inl d.1,d.2)) (D₁.dart s)
    · exact congrArg (fun d : G₂.E' × Bool => (Sum.inr d.1,d.2)) (D₂.dart s)
  folded := by
    constructor
    · rintro (e|e) (f|f) lab site
      · exact congrArg Sum.inl (D₁.folded.outgoing e f (Sum.inl.inj lab) (Sum.inl.inj site))
      · cases lab
      · cases lab
      · exact congrArg Sum.inr (D₂.folded.outgoing e f (Sum.inr.inj lab) (Sum.inr.inj site))
    · rintro (e|e) (f|f) lab site
      · exact congrArg Sum.inl (D₁.folded.incoming e f (Sum.inl.inj lab) (Sum.inl.inj site))
      · cases lab
      · cases lab
      · exact congrArg Sum.inr (D₂.folded.incoming e f (Sum.inr.inj lab) (Sum.inr.inj site))

end Immersion
end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.VisitCover

namespace WellNestedWordProblem.RelativeSurfaceMaps.AttachmentForest.Lift

open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

variable {I E X : Type} {w : Multiword I E} {H G Q : PeripheralGraph w} {d : ℕ}
variable {A : AttachmentForest X G.V}
variable (L : A.Lift H.V d) (C : VisitCover H G d) (P : Projection G Q)
variable (located : L.vertexMap = C.vertexMap)
variable (joins : ∀ e, P.vertexMap (A.child e) = P.vertexMap (A.parent e))

/-- The lifted wedge immerses in the original wedge with its exact
physical edge map. The injectivity of the base edge map says that
every old physical edge comes from just one piece. -/
noncomputable def liftedWedgeImmersion (D : C.Immersion)
    (injective : Function.Injective P.edgeMap) :
    (L.liftedWedgeCover C P located joins).Immersion := by
  have joined (e : X × Fin d) :
      P.vertexMap (L.vertexMap (L.forest.child e)) = P.vertexMap (L.vertexMap (L.forest.parent e)) :=
    ((congrArg P.vertexMap (L.child_projects e.1 e.2)).trans (joins e.1)).trans
      (congrArg P.vertexMap (L.parent_projects e.1 e.2)).symm
  have placed (v : H.V) :
      (L.liftedWedgeCover C P located joins).vertexMap (L.forest.terminal v) =
        P.vertexMap (C.vertexMap v) :=
    (L.forest.map_terminal (P.vertexMap ∘ L.vertexMap) joined v).trans
      (congrArg P.vertexMap (congrFun located v))
  refine ⟨P.edgeMap ∘ D.edgeMap,?_,?_,?_,?_,?_⟩
  · intro e
    exact (placed (H.src e)).trans ((congrArg P.vertexMap (D.source e)).trans (P.source (D.edgeMap e)))
  · intro e
    exact (placed (H.dst e)).trans ((congrArg P.vertexMap (D.target e)).trans (P.target (D.edgeMap e)))
  · intro e
    exact (D.label e).trans (P.label (D.edgeMap e)).symm
  · intro s
    exact (congrArg (fun a : G.E' × Bool => (P.edgeMap a.1,a.2)) (D.dart s)).trans (P.dart (C.visitMap s))
  · constructor
    · intro e f lab glued
      have same := injective lab
      have sites := (D.source e).trans ((congrArg G.src same).trans (D.source f).symm)
      have before := L.eq_of_terminal_and_site (H.src e) (H.src f)
        (by simpa only [located] using sites) glued
      exact D.folded.outgoing e f same before
    · intro e f lab glued
      have same := injective lab
      have sites := (D.target e).trans ((congrArg G.dst same).trans (D.target f).symm)
      have before := L.eq_of_terminal_and_site (H.dst e) (H.dst f)
        (by simpa only [located] using sites) glued
      exact D.folded.incoming e f same before

end WellNestedWordProblem.RelativeSurfaceMaps.AttachmentForest.Lift

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.VisitCover.Immersion.disjointSum
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.AttachmentForest.Lift.liftedWedgeImmersion

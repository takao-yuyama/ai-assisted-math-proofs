import WellNestedWordProblem.MalnormalSpecialQuotients.ForestCover
import WellNestedWordProblem.MalnormalSpecialQuotients.CarrierIncidenceForest

/-! A cover of the lifted slice by the individual black and
red pieces detects injectivity of its downstairs fundamental
group. Distinct red sheets may project to overlapping carriers;
only genuine face incidences are used in this direction. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.FacePotentials
open CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.ChamberGluing WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts
variable {C V A B:Type} [Preorder C] {D:Distance V} {δ Q M:Nat}

theorem nerve_subgraph (d:Arrangement D A B δ Q M) (cell:(A⊕B)→C→Prop)
    (black:∀x a b,cell (.inl a) x→cell (.inl b) x→a=b)
    (red:∀x a b,cell (.inr a) x→cell (.inr b) x→a=b)
    (cross:∀x a b,cell (.inl a) x→cell (.inr b) x→meet (d.black a) (d.red b)):
    nerve cell ≤ carrierGraph d:=by
  rintro (a|a) (b|b) ⟨ne,x,p,q⟩
  · exact (ne (congrArg Sum.inl (black x a b p q))).elim
  · exact cross x a b p q
  · exact cross x b a q p
  · exact (ne (congrArg Sum.inr (red x a b p q))).elim

theorem faithful_cover (d:Arrangement D A B δ Q M) (geo:Geodesic D) (hyp:Rips.FourPoint D δ)
    (P:C→Prop) (o:FreeGroupoid C) (cell:(A⊕B)→Slice P o→Prop)
    (black:∀x a b,cell (.inl a) x→cell (.inl b) x→a=b)
    (red:∀x a b,cell (.inr a) x→cell (.inr b) x→a=b)
    (cross:∀x a b,cell (.inl a) x→cell (.inr b) x→meet (d.black a) (d.red b))
    (connected:∀i,ConnectedPart (cell i)) (simple:∀i,SimplePart (cell i))
    (inter:∀i j,(nerve cell).Adj i j→ConnectedPart (shared cell i j))
    (faces:∀{x y},x≤y→∃i,cell i x ∧ cell i y)
    (v:FreeGroupoid {x//P x}) (r:o⟶(fromPart P).obj v):
    Function.Injective ((fromPart P).mapEnd v):=by
  apply faithful_at P o v r
  exact forest_cover cell inter (fun x=>by obtain ⟨i,p,_⟩:=faces (le_refl x);exact ⟨i,p⟩) faces
    (SimpleGraph.IsAcyclic.anti (nerve_subgraph d cell black red cross) (incidence_forest d geo hyp)) connected simple _

#print axioms faithful_cover
end WellNestedWordProblem.MalnormalSpecialQuotients.FacePotentials

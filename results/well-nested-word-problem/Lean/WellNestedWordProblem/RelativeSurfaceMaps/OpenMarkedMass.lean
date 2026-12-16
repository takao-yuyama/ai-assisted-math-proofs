import WellNestedWordProblem.RelativeSurfaceMaps.WeightedOpenSeams
import WNSurfaceGraphFoldedMass
namespace WellNestedWordProblem.RelativeSurfaceMaps.OpenSeam.Weighted
open WellNestedWordProblem.SurfaceGraph.Seam WellNestedWordProblem.RelativeSurfaceMaps.Rotation
variable {P A C:Type} [Finite P] (site:P→C) (onto:Function.Surjective site) (marked:C→Prop) (tag:A→P)

def dest (q:Open site onto marked tag×Bool):Mark marked:=⟨site (tag q.1.val),q.1.property.1⟩

theorem port_at (c:Mark marked) (q:Ends (dest site onto marked tag) c):tag q.val.1.val=anchor site onto c.val:=by
  have base:site (tag q.val.1.val)=c.val:=congrArg Subtype.val q.property
  exact q.val.1.property.2.trans (congrArg (anchor site onto) base)

def resolvedFiber (c:Mark marked):Ends (dest site onto marked tag) c≃Fiber tag (anchor site onto c.val)×Bool where
  toFun q:=(⟨q.val.1.val,port_at site onto marked tag c q⟩,q.val.2)
  invFun q:=by
    have at_:site (tag q.1.val)=c.val:=(congrArg site q.1.property).trans (site_anchor site onto c.val)
    have keep:Reserved site onto marked (tag q.1.val):=by
      unfold Reserved;rw [at_];exact ⟨c.property,q.1.property⟩
    exact ⟨(⟨q.1.val,keep⟩,q.2),Subtype.ext at_⟩
  left_inv _:=rfl
  right_inv _:=rfl

attribute [local instance] Classical.propDecidable

theorem mass [Fintype A] (w:Mark marked→ℕ) (c:Mark marked):
    total (dest site onto marked tag) (w∘dest site onto marked tag) c=2*Nat.card (Fiber tag (anchor site onto c.val))*w c:=by
  classical
  rw [sum_over]
  have eq (x:Ends (dest site onto marked tag) c):(w∘dest site onto marked tag) x.val=w c:=congrArg w x.property
  simp only [eq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [Fintype.card_congr (resolvedFiber site onto marked tag c),Fintype.card_prod,
    Nat.card_eq_fintype_card,Fintype.card_bool]
  change (Fintype.card (Fiber tag (anchor site onto c.val))*2)*w c=2*Fintype.card (Fiber tag (anchor site onto c.val))*w c
  ac_rfl

#print axioms mass
end WellNestedWordProblem.RelativeSurfaceMaps.OpenSeam.Weighted

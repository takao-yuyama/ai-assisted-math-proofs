import WNSurfaceGraphComponent
import WNSurfaceGraphArbitrarySite
namespace WellNestedWordProblem.SurfaceGraph.Sewing.Midpoints
open WellNestedWordProblem.SurfaceGraph WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning
variable {I E:Type} {X J:I→Type}
variable (W:∀i,J i→Word (X i)) (p:E×Bool≃(i:I)×J i) (t:Choice (Sewing.source p) (Sewing.target p))
local notation "D" => glued W p t
def incidence : ((i:I)×Socket D (.inl i)) ≃ E×Bool where
  toFun:=by rintro ⟨i,v,q⟩; cases q with | enter e=>exact (e,true) | return_ e=>exact (e,false)
  invFun | (e,true)=>⟨_,_,.enter e⟩ | (e,false)=>⟨_,_,.return_ e⟩
  left_inv:=by rintro ⟨i,v,q⟩; cases q <;> rfl
  right_inv:=by rintro ⟨e,b⟩; cases b <;> rfl
def boundary : {i:I}→{v:I⊕E}→Half D (.inl i) v→J i
  | _,_,.enter e=>(p (e,true)).2
  | _,_,.return_ e=>(p (e,false)).2
theorem incidence_name (i:I) (q:Socket D (.inl i)):
    p (incidence W p t ⟨i,q⟩)=⟨i,boundary W p t q.2⟩:=by
  obtain ⟨v,q⟩:=q; cases q <;> rfl
theorem boundary_unique (i:I) (q z:Socket D (.inl i)) (same:boundary W p t q.2=boundary W p t z.2):q=z:=by
  have h:p (incidence W p t ⟨i,q⟩)=p (incidence W p t ⟨i,z⟩):=by rw [incidence_name,incidence_name,same]
  exact eq_of_heq (Sigma.mk.inj ((incidence W p t).injective (p.injective h))).2
theorem glued_rim (i:I) (q:Socket D (.inl i)): localRim D q.2=value FreeGroup.of (W i (boundary W p t q.2)):=by
  obtain ⟨v,q⟩:=q; cases q <;> rfl
#print axioms boundary_unique
end WellNestedWordProblem.SurfaceGraph.Sewing.Midpoints

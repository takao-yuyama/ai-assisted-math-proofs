import WNSurfaceGraphMatchedSockets
namespace WellNestedWordProblem.SurfaceGraph.Sewing
open WellNestedWordProblem.SurfaceGraph.Spanning WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Schreier WellNestedWordProblem.BassSerre MullerSchupp.GroupTree
attribute [local instance] WNPlane.projectInstance
variable {I C H U:Type} {X J:I→Type} [Group H] {t:Rooted U} (a:Action H U t)
/-- Coordinates of all surface pieces, before matching their boundary circles. -/
structure BoundarySystem (X J:I→Type) (C:Type) where
  w:∀i,J i→Word (X i)
  once:∀i,Function.Bijective (letterAt (w i))
  f:∀i,FreeGroup (X i)→*H
  faithful:∀i,Function.Injective (f i)
  site:I→U
  fixed:∀i x,a.act (f i x) (site i)=site i
  elem:C→H
  mid:C→U
  live:∀c,¬IsOfFinOrder (elem c)
  stays:∀c,a.act (elem c) (mid c)=mid c
  land:((i:I)×J i)→C
  frame:((i:I)×J i)→H
  flag:((i:I)×J i)→Bool
  reads:∀b,f b.1 (value FreeGroup.of (w b.1 b.2))=frame b*signed (flag b) (elem (land b))*(frame b)⁻¹
  adj:∀b,t.Adj (a.act (frame b)⁻¹ (site b.1)) (mid (land b))
  stars:∀i (j k:J i) x,
    a.act (f i x) (a.act (frame ⟨i,j⟩) (mid (land ⟨i,j⟩)))=a.act (frame ⟨i,k⟩) (mid (land ⟨i,k⟩))→
      j=k ∧ x∈Subgroup.zpowers (value FreeGroup.of (w i k))
variable {a} (B:BoundarySystem a X J C)
noncomputable def BoundarySystem.approach (b:(i:I)×J i):U:=a.act (B.frame b)⁻¹ (B.site b.1)
private theorem oriented_eval {Y L:Type} [Group L] (f:Y→L) (b:Bool) (w:Word Y):
    value f (oriented b w)=signed b (value f w):=by cases b; exact inverted_value f w; rfl
private theorem sign_conjugate (b s:Bool) (h v:H):
    signed b (h*signed s v*h⁻¹)=h*signed (b==s) v*h⁻¹:=by
  cases b <;> cases s <;> simp [signed,mul_assoc]
def BoundarySystem.double : BoundarySystem a (fun i:I×Bool=>X i.1) (fun i:I×Bool=>J i.1) C where
  w i j:=oriented i.2 (B.w i.1 j)
  once i:=oriented_once _ _ (B.once i.1)
  f i:=B.f i.1
  faithful i:=B.faithful i.1
  site i:=B.site i.1
  fixed i:=B.fixed i.1
  elem:=B.elem
  mid:=B.mid
  live:=B.live
  stays:=B.stays
  land b:=B.land ⟨b.1.1,b.2⟩
  frame b:=B.frame ⟨b.1.1,b.2⟩
  flag b:=b.1.2==B.flag ⟨b.1.1,b.2⟩
  reads b:=by rw [oriented_eval,←signed_map,B.reads ⟨b.1.1,b.2⟩,sign_conjugate]
  adj b:=B.adj ⟨b.1.1,b.2⟩
  stars i j k x h:=by
    obtain ⟨eq,mem⟩:=B.stars _ _ _ _ h
    refine ⟨eq,?_⟩
    rw [oriented_eval]
    cases i.2; simpa only [signed,Bool.false_eq_true,ite_false,Subgroup.zpowers_inv] using mem; exact mem
#print axioms BoundarySystem.double
end WellNestedWordProblem.SurfaceGraph.Sewing

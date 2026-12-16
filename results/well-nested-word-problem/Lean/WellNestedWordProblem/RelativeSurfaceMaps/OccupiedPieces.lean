import WellNestedWordProblem.RelativeSurfaceMaps.FamilyFiberSums
import WellNestedWordProblem.RelativeSurfaceMaps.QuadraticCoverRank
namespace WellNestedWordProblem.RelativeSurfaceMaps.Relative
open WellNestedWordProblem.SurfaceGraph WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Seam
variable {H I:Type} [Group H] {a:I→H} (P:QuadraticFamily a)
abbrev Occupied:={v:P.V // Nonempty (P.J v)}
abbrev Void:={v:P.V // ¬Nonempty (P.J v)}
def occupiedFaces:((v:Occupied P)×P.J v.val)≃(v:P.V)×P.J v where
  toFun q:=⟨q.1.val,q.2⟩
  invFun q:=⟨⟨q.1,⟨q.2⟩⟩,q.2⟩
  left_inv _:=rfl
  right_inv _:=rfl

attribute [local instance] Classical.propDecidable
noncomputable def QuadraticFamily.occupied:QuadraticFamily a where
  V:=Occupied P
  J v:=P.J v.val
  piece v:=P.piece v.val
  sheets:=P.sheets
  positive:=P.positive
  uniform i:=by
    classical
    let tag (s:(v:P.V)×P.J v):=(P.piece s.1).map.port s.2
    let d (s:(v:P.V)×P.J v):=(P.piece s.1).map.degree s.2
    let e:=occupiedFaces P
    change total (tag∘e) (d∘e) i=_
    rw [←P.uniform i,sum_over,sum_over]
    exact Fintype.sum_equiv (restrictEquiv e (tag∘e) tag (fun _=>rfl) i) _ _ (fun _=>rfl)

theorem empty_basis (v:Void P):IsEmpty (P.piece v.val).X:=by
  constructor;intro x
  obtain ⟨occ,_⟩:=(P.piece v.val).once.surjective (x,true)
  exact v.property ⟨occ.1⟩

theorem QuadraticFamily.occupied_defect:
    P.occupied.defect=P.defect+Nat.card (Void P):=by
  classical
  let χ (v:P.V):ℤ:=(Nat.card (P.piece v).X:ℤ)-1
  let e:=Equiv.sumCompl (fun v=>Nonempty (P.J v))
  have split:P.defect=(∑v:Occupied P,χ v.val)+(∑v:Void P,χ v.val):=by
    change (∑v:P.V,χ v)=_
    calc _=∑v:(Occupied P)⊕(Void P),χ (e v):=(Fintype.sum_equiv e _ _ (fun _=>rfl)).symm
         _=_:=Fintype.sum_sum_type _
  have zero (v:Void P):χ v.val= -1:=by let _:=empty_basis P v;simp [χ]
  rw [split];simp only [zero,Finset.sum_const,Finset.card_univ,Nat.card_eq_fintype_card,nsmul_eq_mul]
  change (∑v:Occupied P,χ v.val)=_;ring
#print axioms QuadraticFamily.occupied
#print axioms QuadraticFamily.occupied_defect
end WellNestedWordProblem.RelativeSurfaceMaps.Relative

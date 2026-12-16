import WellNestedWordProblem.RelativeSurfaceMaps.FamilySubstitution
namespace WellNestedWordProblem.RelativeSurfaceMaps.Relative
open WellNestedWordProblem.SurfaceGraph.Seam
variable {V I:Type} {K:V→Type} (f:∀v,K v→I) (w:∀v,K v→ℕ)

private def splitEnds (i:I):Ends (fun q:(v:V)×K v=>f q.1 q.2) i≃(v:V)×Ends (f v) i where
  toFun | ⟨⟨v,k⟩,e⟩=>⟨v,k,e⟩
  invFun | ⟨v,k,e⟩=>⟨⟨v,k⟩,e⟩
  left_inv _:=rfl
  right_inv _:=rfl

theorem family_total [Fintype V] [∀v,Fintype (K v)] (i:I):
    total (fun q:(v:V)×K v=>f q.1 q.2) (fun q=>w q.1 q.2) i=∑v,total (f v) (w v) i:=by
  classical
  simp only [sum_over]
  calc _=∑j:(v:V)×Ends (f v) i,w j.1 j.2.val:=Fintype.sum_equiv (splitEnds f i) _ _ (fun _=>rfl)
       _=_:=Fintype.sum_sigma _

#print axioms family_total
end WellNestedWordProblem.RelativeSurfaceMaps.Relative

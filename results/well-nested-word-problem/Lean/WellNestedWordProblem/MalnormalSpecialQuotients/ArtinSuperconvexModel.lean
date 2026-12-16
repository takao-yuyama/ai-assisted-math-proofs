import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinSuperconvexHull
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinPeripheralModel

/-! The actual superconvex local immersion for a quasiconvex
subgroup of the loop group, including the projection from all
lifted vertices and exact fibres. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Development
open WellNestedWordProblem.MalnormalSpecialQuotients.ArtinHull WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex
noncomputable section
variable {L V:Type} [Fintype L] [Finite V] {E:L→L→Prop} (X:Local E V) (o:V)

theorem superconvex_model_with_development (ir:∀a,¬E a a) (H:Subgroup (Artin E)) (sub:H≤loops X o) (C Q:Nat)
    (hyp:Rips.FourPoint (metric X o) C) (qc:SetConvex (metric X o) (orbitSites X o H) Q):
    let R:=Q+4*C
    ContainsLines (metric X o) (inside X o H R) ∧
    ∃P:Peripheral X,Finite P.W ∧ ∃p:P.W,P.vertex p=o ∧ loops P.Y p=H ∧ sites P.Y p=carrier X o H R ∧
      ∃q:carrier X o H R→P.W,Function.Surjective q ∧
        (∀u,P.vertex (q u)=proj X o ⟨u.val,u.property.1⟩) ∧
        ∀u v,q u=q v ↔ ∃h:H,h.val*v.val=u.val:=by
  classical
  let R:=Q+4*C
  let root:sites X o:=⟨1,o,.nil o⟩
  obtain ⟨lines,stable,conv,at_,B,bound⟩:=main_hull X o H sub C Q hyp qc
  let F:=((ball_finite X o root B).toFinset).image Subtype.val
  have compact (v:carrier X o H R):∃h:H,h.val*v.val∈F:=by
    let w:sites X o:=⟨v.val,v.property.1⟩
    obtain ⟨g,hg,near⟩:=bound w v.property
    let h:H:=⟨g⁻¹,H.inv_mem hg⟩
    let u:sites X o:=⟨h.val*v.val,(stable h _ v.property).1⟩
    have d:dist E (1:Artin E) (g⁻¹*v.val)=dist E v.val g:=by
      rw [←translate_dist (E:=E) g 1 (g⁻¹*v.val),mul_one,mul_inv_cancel_left]
      exact (wordMetric E).symm _ _
    exact ⟨h,Finset.mem_image.mpr ⟨u,(ball_finite X o root B).mem_toFinset.mpr (d.le.trans near),rfl⟩⟩
  exact ⟨lines,finite_model_with_development X o ir H sub (carrier X o H R) conv at_ (fun _ h=>h.1) stable F compact⟩

theorem superconvex_model (ir:∀a,¬E a a) (H:Subgroup (Artin E)) (sub:H≤loops X o) (C Q:Nat)
    (hyp:Rips.FourPoint (metric X o) C) (qc:SetConvex (metric X o) (orbitSites X o H) Q):
    let R:=Q+4*C
    ContainsLines (metric X o) (inside X o H R) ∧
    ∃P:Peripheral X,Finite P.W ∧ ∃p:P.W,P.vertex p=o ∧ loops P.Y p=H ∧
      ∃q:carrier X o H R→P.W,Function.Surjective q ∧
        (∀u,P.vertex (q u)=proj X o ⟨u.val,u.property.1⟩) ∧
        ∀u v,q u=q v ↔ ∃h:H,h.val*v.val=u.val := by
  obtain ⟨lines,P,finite,p,base,loops_,_,q,surj,over_,fibres⟩ :=
    superconvex_model_with_development X o ir H sub C Q hyp qc
  exact ⟨lines,P,finite,p,base,loops_,q,surj,over_,fibres⟩

#print axioms superconvex_model_with_development
#print axioms superconvex_model
end
end WellNestedWordProblem.MalnormalSpecialQuotients.Development

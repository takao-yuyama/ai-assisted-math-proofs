import WNBassFoldedLeaf
import WNBassOppositePorts
import WNSurfaceGraphIntermediateWeights
namespace WellNestedWordProblem.BassSerre.CyclicVertex
open MullerSchupp.GroupTree WNPlane.FreeFactors WellNestedWordProblem.SurfaceGraph WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Schreier
attribute [local instance] WNPlane.projectInstance
variable {G V X:Type} [Group G] {t:Rooted V} {a:Action G V t} {d:Domain a} {o:Orbit a}
variable [DecidableEq X] {u:Fix a (d.point o)≃*FreeGroup X} (W:FoldedLeaf d o u)
noncomputable def FoldedLeaf.conjugator (i:Ports d o):G:=(W.marking.turn i:G)*across d o i
theorem FoldedLeaf.attached (i:Ports d o):
    W.marking.embed (value FreeGroup.of (W.words i)) =
      W.conjugator i*(valueAtPort d (far d o i) W.generator (opposite d o i):G)*(W.conjugator i)⁻¹:=by
  have h:=congrArg Subtype.val (W.marking.reads i)
  change W.marking.embed (value FreeGroup.of (W.words i))=(W.marking.turn i:G)*(valueAtPort d o W.generator i:G)*(W.marking.turn i:G)⁻¹ at h
  rw [h,across_value,FoldedLeaf.conjugator]; group
theorem FoldedLeaf.attached_site (i:Ports d o):
    a.act (W.conjugator i) (d.point (far d o i))=W.marking.site i:=by
  rw [FoldedLeaf.conjugator,act_mul,across_site]; rfl
theorem FoldedLeaf.return_site (i:Ports d o):
    a.act (W.conjugator i)⁻¹ (d.point o)=(germ d (far d o i) (opposite d o i)).dst:=by
  rw [FoldedLeaf.conjugator,mul_inv_rev,act_mul,show a.act ((W.marking.turn i:G)⁻¹) (d.point o)=d.point o from (Fix a (d.point o)).inv_mem (W.marking.turn i).property,CyclicVertex.return_site]

theorem FoldedLeaf.attachment_degree (i:Ports d o) (g:Fix a (d.point (far d o i))) (k:ℕ)
    (power:valueAtPort d (far d o i) W.generator (opposite d o i)=g^k ∨
           valueAtPort d (far d o i) W.generator (opposite d o i)=(g^k)⁻¹):
    Ratio.Same (W.marking.embed (value FreeGroup.of (W.words i))) ((g:G)^k):=by
  rw [W.attached]
  rcases power with eq|eq
  · rw [eq]
    exact Or.inl (isConj_iff.mpr ⟨W.conjugator i,rfl⟩).symm
  · rw [eq]
    exact Or.inr (isConj_iff.mpr ⟨W.conjugator i,rfl⟩).symm
#print axioms FoldedLeaf.attachment_degree
end WellNestedWordProblem.BassSerre.CyclicVertex

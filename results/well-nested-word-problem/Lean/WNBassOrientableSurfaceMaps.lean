import WNBassSurfaceMapModels
import WNSurfaceGraphCoveredPeripherals
namespace WellNestedWordProblem.RelativeSurfaceMaps
open MullerSchupp.GroupTree WNPlane.FreeFactors WellNestedWordProblem.SurfaceGraph WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Schreier
attribute [local instance] WNPlane.projectInstance
variable {G K:Type} [Group G] [Group K] {A:BassSerre.CyclicVertex.CylinderAtlas G} {l:A.Old}
theorem from_orientable (g b:ℕ) (m:Model K g (b+1)) (P:PeripheralData A l m.generators.boundary):
    ∃(chart:Chart A l) (faces:Fin (b+1)≃chart.J),∀j,chart.port (faces j)=P.port j ∧ chart.degree (faces j)=P.degree j:=by
  let f:FreeGroup (WellNestedWordProblem.SurfaceGraph.Name g b)≃*K:=(freePiece m).symm
  let ψ:=P.hom.comp f.toMonoidHom
  have raw (j:Rim.Faces b):f (value FreeGroup.of (Rim.words (g:=g) j))=(m.generators.boundary (Rim.index j))⁻¹:=by
    apply (freePiece m).injective
    rw [map_inv,Rim.free_boundary,Rim.peripheral]
    exact (freePiece m).apply_symm_apply _
  have word (j:Rim.Faces b):ψ (value FreeGroup.of (Rim.words (g:=g) j))=P.turn (Rim.index j)*
      (signed (!(P.sign (Rim.index j))) (BassSerre.CyclicVertex.valueAtPort A.d l.val A.z (P.port (Rim.index j))))^(P.degree (Rim.index j))*(P.turn (Rim.index j))⁻¹:=by
    change P.hom (f _)=_
    rw [raw,map_inv,P.reads,signed_flip,inv_pow]
    group
  have ess (i j:Rim.Faces b) (x:FreeGroup (WellNestedWordProblem.SurfaceGraph.Name g b)) (eq:P.port (Rim.index i)=P.port (Rim.index j))
      (mem:(P.turn (Rim.index j))⁻¹*ψ x*P.turn (Rim.index i)∈Subgroup.zpowers (BassSerre.CyclicVertex.valueAtPort A.d l.val A.z (P.port (Rim.index j)))):
      i=j ∧ x∈Subgroup.zpowers (value FreeGroup.of (Rim.words (g:=g) j)):=by
    obtain ⟨id,n,hn⟩:=P.essential _ _ (f x) eq mem
    refine ⟨Rim.index.injective id,-n,f.injective ?_⟩
    rw [map_zpow,raw,zpow_neg,inv_zpow,inv_inv]; exact hn
  let D:Chart A l:=⟨WellNestedWordProblem.SurfaceGraph.Name g b,Rim.Faces b,Rim.words,Rim.complete,ψ,P.faithful.comp f.injective,
    P.port∘Rim.index,P.degree∘Rim.index,fun j=>P.positive _,fun j=>!(P.sign (Rim.index j)),P.turn∘Rim.index,word,ess⟩
  exact ⟨D,Rim.index.symm,fun j=>⟨congrArg P.port (Rim.index.apply_symm_apply j),congrArg P.degree (Rim.index.apply_symm_apply j)⟩⟩
#print axioms from_orientable
end WellNestedWordProblem.RelativeSurfaceMaps

import WNGraphPairRelativeExtension
import WNGraphPairLiftedAction
namespace WellNestedWordProblem.GraphPair.RelativeVertex
open Monoid WellNestedWordProblem.SurfaceGraph.Presentation WellNestedWordProblem.GraphPair.RelativeTree WellNestedWordProblem.ResidualFreeFactors
variable {V E L R:Type} {A:V→Type} [∀v,Group (A v)] [Group L] [Group R] (D:Graph A E)
variable (o:V) (e:A o≃*Coprod L R) (faith:Function.Injective (inclusion D o))

include faith in
theorem nontrivial_images [Nontrivial L] [Nontrivial R] :
    ∃(a:L) (b:R),inclusion D o (atA e a)≠1 ∧ inclusion D o (atB e b)≠1 := by
  obtain ⟨a,ha⟩:=exists_ne (1:L)
  obtain ⟨b,hb⟩:=exists_ne (1:R)
  have injA:Function.Injective ((inclusion D o).comp (atA e)):=faith.comp (e.symm.injective.comp Coprod.inl_injective)
  have injB:Function.Injective ((inclusion D o).comp (atB e)):=faith.comp (e.symm.injective.comp Coprod.inr_injective)
  exact ⟨a,b,fun h=>ha (injA (h.trans ((inclusion D o).comp (atA e)).map_one.symm)),
    fun h=>hb (injB (h.trans ((inclusion D o).comp (atB e)).map_one.symm))⟩

include faith in
theorem no_relative [Nontrivial L] [Nontrivial R] (ind:Indecomposable (PiOne D))
    (left:∀z (h:D.src z=o),Elliptic o e (h ▸ D.first z))
    (right:∀z (h:D.dst z=o),Elliptic o e (h ▸ D.second z)) : False := by
  classical
  obtain ⟨s,k,proj,_,first,second⟩:=global_section D o e left right
  obtain ⟨a,b,ha,hb⟩:=nontrivial_images D o e faith
  exact two_vertex_obstruction s proj ind k ha hb (first a) (second b)

#print axioms no_relative
end WellNestedWordProblem.GraphPair.RelativeVertex

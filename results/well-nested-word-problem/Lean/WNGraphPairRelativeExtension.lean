import WNGraphPairGraphSections
import WNGraphPairRelativeVertex
import WNGraphPairAffineTree
namespace WellNestedWordProblem.GraphPair.RelativeVertex
open Monoid WellNestedWordProblem.SurfaceGraph WellNestedWordProblem.SurfaceGraph.Presentation WellNestedWordProblem.SurfaceGraph.Spanning
open WellNestedWordProblem.GraphPair.RelativeTree
variable {V E L R:Type} {A:V→Type} [∀v,Group (A v)] [Group L] [Group R] (D:Graph A E)
variable (o:V) (e:A o≃*Coprod L R)

def Elliptic (x:A o) := ∃g:Coprod L R,g⁻¹*e x*g∈Coprod.inl.range ∨ g⁻¹*e x*g∈Coprod.inr.range
noncomputable def replacement (v:V) : A v→*Affine (PiOne D) := by
  classical exact Function.update (fun p=>copy.comp (inclusion D p)) o (twisted e (inclusion D o) copy shift) v

theorem replacement_at : replacement D o e o=twisted e (inclusion D o) copy shift := by classical simp [replacement]

theorem projects_at (v:V) (x:A v) : project (replacement D o e v x)=inclusion D v x := by
  classical
  by_cases same:v=o
  · subst v; rw [replacement_at]; exact projects e _ _ project (fun _=>rfl) shift rfl x
  · simp [replacement,Function.update_of_ne same,project,copy]

theorem adjusted_at (v:V) (x:A v) (ell:∀h:v=o,Elliptic o e (h ▸ x)) :
    ∃u:Affine (PiOne D),project u=1 ∧ replacement D o e v x=u*copy (inclusion D v x)*u⁻¹ := by
  classical
  by_cases same:v=o
  · subst v; rw [replacement_at]; exact twist_peripheral e _ _ project (fun _=>rfl) shift rfl x (ell rfl)
  · exact ⟨1,rfl,by simp [replacement,Function.update_of_ne same]⟩

theorem global_section
    (left:∀z (h:D.src z=o),Elliptic o e (h ▸ D.first z))
    (right:∀z (h:D.dst z=o),Elliptic o e (h ▸ D.second z)) :
    ∃(s:PiOne D→*Affine (PiOne D)) (k:Affine (PiOne D)),
      (∀x,(s x).right=x) ∧ k.right=1 ∧
      (∀a:L,s (inclusion D o (atA e a))=k*copy (inclusion D o (atA e a))*k⁻¹) ∧
      (∀b:R,s (inclusion D o (atB e b))=k*(shift*copy (inclusion D o (atB e b))*shift⁻¹)*k⁻¹) := by
  choose p lp la using fun z=>adjusted_at D o e (D.src z) (D.first z) (left z)
  choose q rp ra using fun z=>adjusted_at D o e (D.dst z) (D.second z) (right z)
  let d:=vertexLift D copy (replacement D o e) p q la ra
  let s:=representation D d
  let frame:=gauge D.tree d.cross o
  have proj:project.comp s=MonoidHom.id (PiOne D):=normalized_section D project copy (fun _=>rfl) (replacement D o e)
    (projects_at D o e) p q lp rp la ra
  have val (x:A o) : s (inclusion D o x)=frame*twisted e (inclusion D o) copy shift x*frame⁻¹ := by
    rw [show s (inclusion D o x)=vert D d o x from vertex_value D d o x]
    change frame*(replacement D o e o x)*frame⁻¹=_
    rw [replacement_at]
  exact ⟨s,frame,fun x=>DFunLike.congr_fun proj x,frame_projects D project copy (fun _=>rfl) p q lp rp o,fun a=>by rw [val,onA],fun b=>by rw [val,onB]⟩

#print axioms global_section
end WellNestedWordProblem.GraphPair.RelativeVertex

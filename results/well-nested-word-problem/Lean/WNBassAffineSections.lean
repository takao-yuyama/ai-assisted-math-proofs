import WNBassCyclicProjection
import WNBassCyclicAttachments
import WNGraphPairRelativeVertex
import WNGraphPairAffineTree
namespace WellNestedWordProblem.BassSerre.CyclicVertex
open MullerSchupp.GroupTree WNPlane.FreeFactors WellNestedWordProblem.GraphPair.RelativeTree WellNestedWordProblem.GraphPair.RelativeVertex Monoid
attribute [local instance] WNPlane.projectInstance
variable {G V L R:Type} [Group G] [Group L] [Group R] {t:Rooted V} {a:Action G V t} (d:Domain a)
variable (o:Orbit a) (e:Fix a (d.point o)≃*Coprod L R)

def Ell (x:Fix a (d.point o)) := ∃g:Coprod L R,g⁻¹*e x*g∈Coprod.inl.range ∨ g⁻¹*e x*g∈Coprod.inr.range
noncomputable def changed : LabelFamily (Z:=Affine G) d:=by
  classical exact Function.update (fun v=>copy.comp (Fix a (d.point v)).subtype) o (twisted e (Fix a (d.point o)).subtype copy shift)

theorem at_root : changed d o e o=twisted e (Fix a (d.point o)).subtype copy shift:=by classical simp [changed]
theorem projects_all (v:Orbit a) (x:Fix a (d.point v)) : project (changed d o e v x)=x:=by
  classical
  by_cases same:v=o
  · subst v; rw [at_root]; exact projects e _ _ project (fun _=>rfl) shift rfl x
  · simp [changed,Function.update_of_ne same,project,copy]
theorem adjustment (v:Orbit a) (x:Fix a (d.point v)) (ell:∀h:v=o,Ell d o e (h ▸ x)) :
    ∃p:Affine G,p.right=1 ∧ changed d o e v x=p*copy (x:G)*p⁻¹ := by
  classical
  by_cases same:v=o
  · subst v; rw [at_root]; exact twist_peripheral e _ _ project (fun _=>rfl) shift rfl x (ell rfl)
  · exact ⟨1,rfl,by simp [changed,Function.update_of_ne same]⟩

variable (z:∀q,Rim (a:=a) (representative d q)) (span:∀q (v:Rim (a:=a) (representative d q)),∃n:ℤ,z q^n=v)
include span in
theorem section_lifts (no:NoInversion a)
    (left:∀q,let r:=representative d q; ∀h:orbitOf a r.src=o,Ell d o e (h ▸ leftRim d r (z q)))
    (right:∀q,let r:=representative d q; ∀h:orbitOf a r.dst=o,Ell d o e (h ▸ rightRim d r (z q))) :
    ∃(σ:G→*Affine G) (k:Affine G),(∀g,(σ g).right=g) ∧ k.right=1 ∧
      (∀x:L,σ (atA e x:G)=k*copy (atA e x:G)*k⁻¹) ∧
      (∀y:R,σ (atB e y:G)=k*(shift*copy (atB e y:G)*shift⁻¹)*k⁻¹) := by
  let f:=changed d o e
  choose p lp la using fun q=>adjustment d o e _ (leftRim d _ (z q)) (left q)
  choose r rp ra using fun q=>adjustment d o e _ (rightRim d _ (z q)) (right q)
  let s (q:EdgeClass a):=p q*copy (generator d q)*(r q)⁻¹
  have cross (q):project (s q)=generator d q:=by change (s q).right=_; simp [s,lp,rp,copy]
  have ok:Agreement f s:=by
    apply cyclic_agreement f s z span
    intro q; change changed d o e _ _=s q*changed d o e _ _*(s q)⁻¹
    rw [la,ra,port_conjugate,map_mul,map_mul,map_inv]
    change p q*(copy (generator d q)*copy _*(copy (generator d q))⁻¹)*(p q)⁻¹=_
    unfold s; group
  let labels:=agreedLabels f s no ok
  let frame:=pot labels (d.point o)
  have rep (h:Fix a (d.point o)):develop labels h=frame*twisted e (Fix a (d.point o)).subtype copy shift h*frame⁻¹:=by
    have eq:=develops_stabilizer f s no ok o h
    change develop labels h=frame*changed d o e o h*frame⁻¹ at eq
    rwa [at_root] at eq
  exact ⟨develop labels,frame,develops_over f s no ok project (projects_all d o e) cross,
    (pot_projects f s no ok project (projects_all d o e) cross (d.point o)).trans (coord_point d o),
    fun x=>by rw [rep,onA]; rfl,fun y=>by rw [rep,onB]; rfl⟩

#print axioms section_lifts
end WellNestedWordProblem.BassSerre.CyclicVertex

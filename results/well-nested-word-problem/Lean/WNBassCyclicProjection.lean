import WNBassCyclicTransport
import WNBassGeneration
namespace WellNestedWordProblem.BassSerre
open MullerSchupp.GroupTree WNPlane.FreeFactors
attribute [local instance] WNPlane.projectInstance
variable {G Z V:Type} [Group G] [Group Z] {t:Rooted V} {a:Action G V t} {d:Domain a}
variable (f:LabelFamily (Z:=Z) d) (s:EdgeClass a→Z) (no:NoInversion a) (ok:Agreement f s)
variable (π:Z→*G) (lifted:∀q (x:Fix a (d.point q)),π (f q x)=x)
variable (cross:∀q,π (s q)=generator d q)

include lifted in
theorem twist_projects (g:G) (v:V) : π (twist d f g v)=defect d g v := by
  have m:defect d g v∈Fix a (d.point (orbitOf a v)):=defect_fixes d g v
  rw [twist,localValue,valueAt,dite_eq_left m]; exact lifted _ _

include lifted cross in
theorem edge_projects (e:Edge t) : π ((agreedLabels f s no ok).edge e)=stepValue d e := by
  obtain ⟨q,g,b,rfl⟩:=presented d e
  change π (readEdge f s _)=_
  rw [moved_value f s no ok]
  have forward:π (forwardValue f s q g)=stepValue d (a.onEdge g (representative d q)):=by
    simp only [forwardValue,map_mul,map_inv,twist_projects f π lifted,cross,step_move]; rfl
  cases b
  · simp only [Bool.false_eq_true,ite_false,map_inv,points,step_rev,forward]
  · exact forward

include lifted cross in
theorem pot_projects (v:V) : π (pot (agreedLabels f s no ok) v)=coord d v := by
  by_cases h:v=t.root
  · subst v
    have root:coord d t.root=1:=by simpa only [d.start] using coord_point d (orbitOf a t.root)
    rw [root,show pot (agreedLabels f s no ok) t.root=1 from potential_root _,map_one]
  · let e:Edge t:=⟨t.parent v,v,Or.inr ⟨h,rfl⟩⟩
    rw [show pot (agreedLabels f s no ok) v=pot (agreedLabels f s no ok) (t.parent v)*(agreedLabels f s no ok).edge e from pot_edge _ e,
      map_mul,pot_projects (t.parent v),edge_projects f s no ok π lifted cross]
    change coord d (t.parent v)*((coord d (t.parent v))⁻¹*coord d v)=_
    exact mul_inv_cancel_left _ _
termination_by t.height v
decreasing_by have :=t.lower v h; omega

include lifted cross in
theorem develops_over (g:G) : π (develop (agreedLabels f s no ok) g)=g := by
  rw [computes _ g t.root]
  simp only [map_mul,map_inv,pot_projects f s no ok π lifted cross,twist_projects f π lifted,defect]
  group

theorem develops_stabilizer (q:Orbit a) (x:Fix a (d.point q)) :
    let k:=pot (agreedLabels f s no ok) (d.point q)
    develop (agreedLabels f s no ok) x=k*f q x*k⁻¹ := by
  have fix:a.act x (d.point q)=d.point q:=x.property
  dsimp only
  rw [computes _ (x:G) (d.point q)]
  simp only [twist,defect,fix,coord_point,inv_one,one_mul,mul_one,local_point]

#print axioms develops_over
end WellNestedWordProblem.BassSerre

import WNBassVertexStarCriterion
namespace WellNestedWordProblem.BassSerre.CyclicVertex
open MullerSchupp.GroupTree WNPlane.FreeFactors
attribute [local instance] WNPlane.projectInstance
variable {G V:Type} [Group G] {t:Rooted V} {a:Action G V t} (d:Domain a) (o:Orbit a)

theorem unnormalized (y:V) (e:t.Adj (d.point o) y):∃(i:Ports d o) (g:G),a.act g (oriented d o i).src=d.point o ∧ a.act g (oriented d o i).dst=y:=by
  obtain ⟨q,g,b,eq⟩:=presented d ⟨d.point o,y,e⟩
  have typ {x:V} (h:a.act g x=d.point o):orbitOf a x=o:=by
    rw [←orbit_act a g x,h,d.class_point]
  cases b
  · have left:a.act g (representative d q).dst=d.point o:=congrArg Edge.src eq
    have right:a.act g (representative d q).src=y:=congrArg Edge.dst eq
    exact ⟨.inr ⟨q,typ left⟩,g,left,right⟩
  · have left:a.act g (representative d q).src=d.point o:=congrArg Edge.src eq
    have right:a.act g (representative d q).dst=y:=congrArg Edge.dst eq
    exact ⟨.inl ⟨q,typ left⟩,g,left,right⟩

theorem germ_cover (y:V) (e:t.Adj (d.point o) y):∃(i:Ports d o) (g:Fix a (d.point o)),a.act g (germ d o i).dst=y:=by
  obtain ⟨i,h,left,right⟩:=unnormalized d o y e
  let s:=oriented d o i
  let c:=coord d s.src
  have sits:a.act c (d.point o)=s.src:=by simpa only [c,s,home,origin] using locates d s.src
  have fix:a.act (h*c) (d.point o)=d.point o:=by rw [act_mul,sits]; exact left
  refine ⟨i,⟨h*c,fix⟩,?_⟩
  change a.act (h*c) (a.act c⁻¹ s.dst)=y
  rwa [←act_mul,mul_inv_cancel_right]

variable (z:∀q,Rim (a:=a) (representative d q))
theorem rim_moves (i:Ports d o) : a.act (valueAtPort d o z i:G) (germ d o i).dst=(germ d o i).dst:=by
  have act (c b:G) (y:V) (fixed:a.act b y=y):a.act (c⁻¹*b*c) (a.act c⁻¹ y)=a.act c⁻¹ y:=by
    rw [←act_mul,mul_inv_cancel_right,act_mul,fixed]
  rcases i with ⟨q,h⟩|⟨q,h⟩ <;> subst o
  · exact act (coord d (representative d q).src) (z q:G) _ (z q).property.2
  · exact act (coord d (representative d q).dst) (z q:G) _ (z q).property.1
#print axioms germ_cover
#print axioms rim_moves
end WellNestedWordProblem.BassSerre.CyclicVertex

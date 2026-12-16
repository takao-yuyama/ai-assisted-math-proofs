import WNBassGermCoverage
namespace WellNestedWordProblem.BassSerre.CyclicVertex
open MullerSchupp.GroupTree WNPlane.FreeFactors
attribute [local instance] WNPlane.projectInstance
variable {G V:Type} [Group G] {t:Rooted V} {a:Action G V t} (d:Domain a) (o:Orbit a)
noncomputable def far (i:Ports d o):Orbit a:=orbitOf a (oriented d o i).dst
noncomputable def opposite : (i:Ports d o)→Ports d (far d o i)
  | .inl ⟨q,_⟩=>.inr ⟨q,rfl⟩
  | .inr ⟨q,_⟩=>.inl ⟨q,rfl⟩
noncomputable def across (i:Ports d o):G:=stepValue d (oriented d o i)
theorem reverse_edge (i:Ports d o):oriented d (far d o i) (opposite d o i)=(oriented d o i).rev:=by cases i <;> rfl
theorem across_site (i:Ports d o):a.act (across d o i) (d.point (far d o i))=(germ d o i).dst:=by
  let e:=oriented d o i
  change a.act ((coord d e.src)⁻¹*coord d e.dst) (home d e.dst)=a.act (coord d e.src)⁻¹ e.dst
  rw [act_mul,locates]
theorem return_site (i:Ports d o):a.act (across d o i)⁻¹ (d.point o)=(germ d (far d o i) (opposite d o i)).dst:=by
  rw [germ,reverse_edge]
  let e:=oriented d o i
  have homeEq:home d e.src=d.point o:=congrArg d.point (origin d o i)
  change a.act (((coord d e.src)⁻¹*coord d e.dst)⁻¹) (d.point o)=a.act (coord d e.dst)⁻¹ e.src
  rw [←homeEq,mul_inv_rev,inv_inv,act_mul,locates]

variable (z:∀q,Rim (a:=a) (representative d q))
theorem across_value (i:Ports d o):
    (valueAtPort d o z i:G)=across d o i*(valueAtPort d (far d o i) z (opposite d o i):G)*(across d o i)⁻¹:=by
  rcases i with ⟨q,h⟩|⟨q,h⟩ <;> subst o
  · exact port_conjugate d (representative d q) (z q)
  · let e:=representative d q
    change (rightRim d e (z q):G)=stepValue d e.rev*(leftRim d e (z q):G)*(stepValue d e.rev)⁻¹
    rw [step_rev,port_conjugate]; group

#print axioms across_site
#print axioms across_value
end WellNestedWordProblem.BassSerre.CyclicVertex

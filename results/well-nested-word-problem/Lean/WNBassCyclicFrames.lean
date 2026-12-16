import WNBassOppositePorts
import WNSurfaceGraphTwistedLetters
namespace WellNestedWordProblem.BassSerre.CyclicVertex
open MullerSchupp.GroupTree WNPlane.FreeFactors WellNestedWordProblem.SurfaceGraph.Polygon
attribute [local instance] WNPlane.projectInstance
variable {G V:Type} [Group G] {t:Rooted V} {a:Action G V t} (d:Domain a) (o:Orbit a) (i:Ports d o)
variable (h:Fix a (d.point o)) (g:Fix a (d.point (far d o i)))
noncomputable def socketFrame (r:ℤ):G:=(h:G)*across d o i*(g:G)^(-r)
theorem socket_center (r:ℤ):
    a.act (socketFrame d o i h g r) (d.point (far d o i))=a.act h (germ d o i).dst:=by
  have z:a.act ((g:G)^(-r)) (d.point (far d o i))=d.point (far d o i):=(Fix a _).zpow_mem g.property _
  rw [socketFrame,act_mul,z,act_mul,across_site]
theorem socket_direction (r:ℤ):
    a.act (socketFrame d o i h g r)⁻¹ (d.point o)=a.act ((g:G)^r) (germ d (far d o i) (opposite d o i)).dst:=by
  have x:a.act (h:G)⁻¹ (d.point o)=d.point o:=(Fix a _).inv_mem h.property
  rw [socketFrame,mul_inv_rev,mul_inv_rev,zpow_neg,inv_inv,act_mul,act_mul,x,return_site]

variable (z:∀q,Rim (a:=a) (representative d q))
theorem socket_value (r:ℤ) (ex k:ℤ) (agree:valueAtPort d (far d o i) z (opposite d o i)=g^ex):
    (h:G)*(valueAtPort d o z i:G)^k*(h:G)⁻¹=socketFrame d o i h g r*(g:G)^(ex*k)*(socketFrame d o i h g r)⁻¹:=by
  have move:(valueAtPort d o z i:G)=(MulAut.conj (across d o i)) ((g:G)^ex):=(across_value d o z i).trans (by rw [agree]; rfl)
  rw [move,←map_zpow,←zpow_mul,MulAut.conj_apply,socketFrame,mul_inv_rev,mul_inv_rev,←zpow_neg]
  have eq:(g:G)^(-r)*(g:G)^(ex*k)*(g:G)^(-(-r))=(g:G)^(ex*k):=by rw [←zpow_add,←zpow_add]; congr 1; omega
  calc (h:G)*(across d o i*(g:G)^(ex*k)*(across d o i)⁻¹)*(h:G)⁻¹ =
      (h:G)*(across d o i*((g:G)^(-r)*(g:G)^(ex*k)*(g:G)^(-(-r)))*(across d o i)⁻¹)*(h:G)⁻¹ := by rw [eq]
       _ = _ := by group
#print axioms socket_direction
#print axioms socket_value
end WellNestedWordProblem.BassSerre.CyclicVertex

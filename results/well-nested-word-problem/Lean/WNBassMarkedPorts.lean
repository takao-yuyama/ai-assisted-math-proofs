import WNBassVertexStarCriterion
import WNSurfaceGraphFactorRims
namespace WellNestedWordProblem.BassSerre.CyclicVertex
open MullerSchupp.GroupTree WNPlane.FreeFactors WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Schreier
attribute [local instance] WNPlane.projectInstance
variable {G V X:Type} [Group G] {t:Rooted V} {a:Action G V t} (d:Domain a) (o:Orbit a) (z:∀q,Rim (a:=a) (representative d q))
theorem value_eq (w:List (WellNestedWordProblem.GraphPair.Direction X)) : value FreeGroup.of w=eval w := by
  unfold value eval
  congr 1
  apply List.map_congr_left
  rintro ⟨x,b⟩ _; cases b <;> rfl

structure Marked (v:Multiword (Ports d o) X) where
  basis:FreeGroup X≃*Fix a (d.point o)
  turn:Ports d o→Fix a (d.point o)
  reads:∀i,basis (value FreeGroup.of (v i))=turn i*valueAtPort d o z i*(turn i)⁻¹

theorem marked [DecidableEq X] (u:Fix a (d.point o)≃*FreeGroup X) {v:Multiword (Ports d o) X}
    (rep:Represents (multiword d o z u) v) : Nonempty (Marked d o z v) := by
  obtain ⟨φ,rot⟩:=rep
  choose g eq using rot
  let b:=φ.symm.trans u.symm
  refine ⟨⟨b,fun i=>(b (g i))⁻¹,fun i=>?_⟩⟩
  rw [value_eq,eq,map_mul,map_mul,map_inv,reads]
  simp [b]

variable {d o z} {v:Multiword (Ports d o) X} (F:Marked d o z v)
def Marked.embed : FreeGroup X→*G:=(Fix a (d.point o)).subtype.comp F.basis.toMonoidHom
noncomputable def Marked.site (j:Ports d o) := a.act (F.turn j:G) (germ d o j).dst
theorem Marked.touches (j:Ports d o) : t.Adj (d.point o) (F.site j) := by
  have h:=a.edge (F.turn j:G) (germ d o j).edge
  rw [starts,show a.act (F.turn j:G) (d.point o)=d.point o from (F.turn j).property] at h
  exact h

theorem Marked.detect (no:NoInversion a) (span:∀q (w:Rim (a:=a) (representative d q)),∃n:ℤ,z q^n=w)
    (i j:Ports d o) (x:FreeGroup X) (hit:a.act (F.embed x) (F.site i)=F.site j) :
    i=j ∧ x∈Subgroup.zpowers (value FreeGroup.of (v j)) :=
  remark_stars F.basis.toMonoidHom (Fix a (d.point o)).subtype a (fun i=>(germ d o i).dst)
    (valueAtPort d o z) id F.turn (fun j=>value FreeGroup.of (v j)) (fun _=>true)
    F.basis.injective Function.injective_id (fun j=>F.reads j) (ground d o z no span) i j x hit

#print axioms Marked.detect
end WellNestedWordProblem.BassSerre.CyclicVertex

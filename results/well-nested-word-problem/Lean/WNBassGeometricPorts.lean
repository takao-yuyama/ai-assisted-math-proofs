import WNBassCyclicAttachments
import WNGeometryCyclicSubdivision
namespace WellNestedWordProblem.BassSerre
open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WellNestedWordProblem.Geometry.CyclicStabilizers
attribute [local instance] WNPlane.projectInstance
variable {G V:Type} [Group G] {t:Rooted V} {a:Action G V t}
def downward (u:Upper t) : Edge t:=⟨u.val,t.parent u.val,Or.inl ⟨u.property,rfl⟩⟩
theorem orbit_ends {u:Upper t} {e:Edge t} (p:Ends t u e.src e.dst) : orbitEdge a (downward u)=orbitEdge a e := by
  obtain ⟨l,r⟩|⟨l,r⟩:=p
  · exact congrArg (orbitEdge a) (Edge.ext l r)
  · have eq:(downward u).rev=e:=Edge.ext r l
    rw [←eq,orbitEdge_rev]
theorem orbit_moved (g:G) (u:Upper t) : orbitEdge a (downward (moveEdge a g u))=orbitEdge a (downward u) :=
  (orbit_ends (e:=a.onEdge g (downward u)) (moveEdge_spec a g u)).trans (orbitEdge_move ..)

theorem finite_edge_classes (es:FiniteEdgeOrbits a) : Finite (EdgeClass a) := by
  obtain ⟨ls,all⟩:=es
  apply WNPlane.finite_of_list (ls.map (fun u=>orbitEdge a (downward u)))
  intro q
  obtain ⟨u,ue⟩:=endpoints t q.out.edge
  obtain ⟨v,hv,g,moves⟩:=all u
  apply List.mem_map.mpr
  exact ⟨v,hv,(orbit_moved g v).symm.trans ((congrArg (fun w=>orbitEdge a (downward w)) moves).trans
    ((orbit_ends (e:=q.out) ue).trans (Quotient.out_eq _)))⟩

def CyclicEdges (a:Action G V t) : Prop:=∀e:Edge t,∃z:Rim (a:=a) e,∀v:Rim (a:=a) e,∃n:ℤ,z^n=v

theorem geometric_edges (cyclic:∀x y,t.Adj x y → (letI:=WellNestedWordProblem.Geometry.Electric.Combing.toGroup G; Nonempty (Multiplicative ℤ≃*(fixes a x ⊓ fixes a y:Subgroup G)))) : CyclicEdges a := by
  have agree:WellNestedWordProblem.Geometry.Electric.Combing.toGroup G=(inferInstance:Group G):=Group.ext rfl
  have pow (x:G) (k:ℤ):(letI:=WellNestedWordProblem.Geometry.Electric.Combing.toGroup G; x^k)=x^k:=congrArg (fun S:Group G=>letI:=S; x^k) agree
  intro e
  have raw:(letI:=WellNestedWordProblem.Geometry.Electric.Combing.toGroup G; ∃z:G,(a.act z e.src=e.src ∧ a.act z e.dst=e.dst) ∧ ∀v:G,a.act v e.src=e.src → a.act v e.dst=e.dst → ∃n:ℤ,z^n=v):=by
    letI:=WellNestedWordProblem.Geometry.Electric.Combing.toGroup G
    let H:=fixes a e.src ⊓ fixes a e.dst
    obtain ⟨f⟩:=cyclic e.src e.dst e.edge
    let _ : IsCyclic H:=isCyclic_of_surjective f f.surjective
    obtain ⟨z,all⟩:=isCyclic_iff_exists_zpowers_eq_top.mp ‹IsCyclic H›
    refine ⟨z,z.property,fun v l r=>?_⟩
    let v':H:=⟨v,l,r⟩
    obtain ⟨n,eq⟩:=Subgroup.mem_zpowers_iff.mp (show v'∈Subgroup.zpowers z by rw [all]; trivial)
    exact ⟨n,congrArg Subtype.val eq⟩
  obtain ⟨z,live,all⟩:=raw
  refine ⟨⟨z,live⟩,fun v=>?_⟩
  obtain ⟨n,eq⟩:=all v v.property.1 v.property.2
  exact ⟨n,Subtype.ext ((pow z n).symm.trans eq)⟩

variable (d:Domain a)
theorem rim_generators (cyclic:CyclicEdges a) :
    ∃z:∀q,Rim (a:=a) (representative d q),∀q (h:Rim (a:=a) (representative d q)),∃n:ℤ,z q^n=h := by
  choose z hz using fun q=>cyclic (representative d q)
  exact ⟨z,hz⟩

#print axioms finite_edge_classes
#print axioms rim_generators
end WellNestedWordProblem.BassSerre

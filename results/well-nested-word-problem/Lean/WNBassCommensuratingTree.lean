import WNBassGeometricPorts
import WNShortPowers
import WNPlaneMapDiscrepancy

namespace WellNestedWordProblem.BassSerre.CyclicVertex
open MullerSchupp.GroupTree WNPlane.FreeFactors MullerSchupp.ParentCosets WNPlane.ShortCoset
attribute [local instance] WNPlane.projectInstance
variable {G V:Type} [Group G] {t:Rooted V} {a:Action G V t}
def LiveEdges (a:Action G V t) := ∀(x y:V),t.Adj x y → ∃g:G,InfiniteOrder g ∧ a.act g x=x ∧ a.act g y=y
def LocallyCommutes (a:Action G V t) := ∀(v:V) (x y:G),a.act x v=v → a.act y v=v → Commute x y

theorem root_neighbor (v:V) (away:v≠t.root) : ∃w:V,t.Adj t.root w := by
  by_cases first:t.parent v=t.root
  · exact ⟨v,Or.inr ⟨away,first⟩⟩
  · exact root_neighbor (t.parent v) first
termination_by t.height v
decreasing_by have :=t.lower v away; omega

theorem belongs_to_line (no:¬Nonempty (WNPlane.PlaneEmbedding G)) (live:LiveEdges a) (comm:LocallyCommutes a)
    (c:G) (infinite:InfiniteOrder c) (root:a.act c t.root=t.root)
    (v:V) (x:G) (xi:InfiniteOrder x) (atV:a.act x v=v) : Related c x := by
  by_cases start:v=t.root
  · subst v; exact WellNestedWordProblem.ShortPowers.related_of_commute no c x infinite xi (comm _ _ _ root atV)
  · obtain ⟨s,si,up,down⟩:=live (t.parent v) v (Or.inr ⟨start,rfl⟩)
    exact related_trans (belongs_to_line no live comm c infinite root (t.parent v) s si up)
      (WellNestedWordProblem.ShortPowers.related_of_commute no s x si xi (comm _ _ _ down atV))
termination_by t.height v
decreasing_by have :=t.lower v start; omega

theorem global_line (none:¬∃v,∀g,a.act g v=v) (no:¬Nonempty (WNPlane.PlaneEmbedding G))
    (live:LiveEdges a) (comm:LocallyCommutes a) : ∃c:G,InfiniteOrder c ∧ commensuratorSubgroup c=⊤ := by
  obtain ⟨g,ng⟩:∃g:G,a.act g t.root≠t.root:=by by_contra! fixed; exact none ⟨t.root,fixed⟩
  obtain ⟨w,adj⟩:=root_neighbor _ ng
  obtain ⟨c,inf,fix,_⟩:=live t.root w adj
  refine ⟨c,inf,top_unique (fun x _=>?_ )⟩
  change Related c (conj x c)
  apply belongs_to_line no live comm c inf fix (a.act x t.root) _ (infinite_conj x inf)
  change a.act (x*c*x⁻¹) (a.act x t.root)=_
  rw [←act_mul,inv_mul_cancel_right,act_mul,fix]

theorem representatives_commute (d:Domain a) (stars:∀q,IsMulCommutative (Fix a (d.point q))) : LocallyCommutes a := by
  intro v x y fx fy
  let x':Fix a v:=⟨x,fx⟩
  let y':Fix a v:=⟨y,fy⟩
  have comm:toHome d v x'*toHome d v y'=toHome d v y'*toHome d v x':=isMulCommutative_iff.mp (stars _) _ _
  have eq:=congrArg Subtype.val comm
  change ((coord d v)⁻¹*x*coord d v)*((coord d v)⁻¹*y*coord d v)=((coord d v)⁻¹*y*coord d v)*((coord d v)⁻¹*x*coord d v) at eq
  have back:=congrArg (MulAut.conj (coord d v)) eq
  change x*y=y*x
  simpa only [map_mul,MulAut.conj_apply,mul_assoc,mul_inv_cancel_left,inv_mul_cancel_left,mul_inv_cancel,inv_mul_cancel,mul_one,one_mul] using back

#print axioms global_line
end WellNestedWordProblem.BassSerre.CyclicVertex

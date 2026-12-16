import WellNestedWordProblem.RelativeSurfaceMaps.CoreValence
import WellNestedWordProblem.RelativeSurfaceMaps.CoreEdgeCensus
namespace WellNestedWordProblem.RelativeSurfaceMaps.CoreGraph
open WellNestedWordProblem.SurfaceGraph.Spanning WellNestedWordProblem.SurfaceGraph.Polygon
variable {V E:Type} [Fintype V] [Fintype E] {src dst:E→V} (t:Choice src dst)

theorem side_chord (leafless:∀v,2≤degree src dst v) (e:E) (side:V→Bool)
    (cross:side (src e)≠side (dst e)) (other:∀b,b≠e→side (src b)=side (dst b)) (c:Bool):
    ∃f:NonTree t,side (src f.val)=c:=by
  classical
  let vs:=Finset.univ.filter (fun v=>side v=c)
  let ins:=Finset.univ.filter (fun f=>f≠e ∧ side (src f)=c)
  let w (v:V):ℕ:=if side v=c then 1 else 0
  have lo:2*vs.card≤∑v,degree src dst v*w v:=by
    have h:=Finset.sum_le_sum (s:=Finset.univ) (fun v _=>Nat.mul_le_mul_right (w v) (leafless v))
    rw [←Finset.mul_sum] at h
    simpa [w,vs] using h
  have weight (f:E):w (src f)+w (dst f)=2*(if f∈ins then 1 else 0)+(if f=e then 1 else 0):=by
    by_cases same:f=e
    · subst f
      cases lhs:side (src e) <;>cases rhs:side (dst e) <;>cases c <;>simp_all [w,ins]
    · rw [show w (dst f)=w (src f) by simp [w,other f same]]
      by_cases yes:side (src f)=c <;>simp [w,ins,same,yes]
  have totals:=weighted src dst w
  simp_rw [weight] at totals
  rw [Finset.sum_add_distrib,←Finset.mul_sum] at totals
  have size:vs.card ≤ ins.card:=by
    have eval_:(∑f:E,if f∈ins then 1 else 0)=ins.card:=by simp
    have single:(∑f:E,if f=e then 1 else 0)=1:=by simp
    rw [eval_,single] at totals;omega
  have has:vs.Nonempty:=by
    by_cases h:side (src e)=c
    · exact ⟨src e,by simp [vs,h]⟩
    · have eq:side (dst e)=c:=by cases l:side (src e) <;>cases r:side (dst e) <;>cases c <;>simp_all
      exact ⟨dst e,by simp [vs,eq]⟩
  obtain ⟨m,mem,low⟩:=Finset.exists_min_image vs t.tree.height has
  by_contra! none
  have treeEdge (f:E) (in_:f∈ins):inTree t f:=by
    by_contra nope
    exact none ⟨f,nope⟩ (Finset.mem_filter.mp in_).2.2
  let kid (f:E):V:=if h:f∈ins then (treeEdge f h).choose else m
  have pair (f:E) (hf:f∈ins):∃r:kid f≠t.tree.root,t.bond (kid f) r=f:=by
    simpa [kid,hf] using (treeEdge f hf).choose_spec
  have small:ins.card≤(vs.erase m).card:=by
    apply Finset.card_le_card_of_injOn kid
    · intro f hf
      obtain ⟨r,b⟩:=pair f hf
      have ends:=t.joins (kid f) r
      rw [b] at ends
      obtain ⟨ne,same⟩:f≠e ∧ side (src f)=c:=(Finset.mem_filter.mp hf).2
      have d:side (dst f)=c:=(other f ne).symm.trans same
      have inside:side (kid f)=c ∧ side (t.tree.parent (kid f))=c:=by
        rcases ends with ⟨l,r⟩|⟨l,r⟩ <;>simp_all
      apply Finset.mem_erase.mpr
      refine ⟨?_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,inside.1⟩⟩
      intro eq
      have ph:=t.tree.lower (kid f) r
      have comp:=low (t.tree.parent (kid f)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,inside.2⟩)
      rw [←eq] at comp;omega
    · intro f hf g hg eq
      obtain ⟨r,l⟩:=pair f hf
      obtain ⟨s,u⟩:=pair g hg
      exact l.symm.trans ((congrArg (fun q:offRoot t=>t.bond q.val q.property) (show (⟨kid f,r⟩:offRoot t)=⟨kid g,s⟩ from Subtype.ext eq)).trans u)
  have less:=Finset.card_erase_lt_of_mem mem
  omega

theorem separating_twice {I:Type} [Fintype I] [DecidableEq E] (leafless:∀v,2≤degree src dst v)
    (w:I→Word E) (v:I→V) (traces:∀i,Trace src dst (v i) (w i) (v i))
    (irr:¬WellNestedWordProblem.GraphPair.Whitehead.HasFreeSplitting (fun i=>contract t (w i))) (e:E) (side:V→Bool)
    (cross:side (src e)≠side (dst e)) (other:∀b,b≠e→side (src b)=side (dst b)):
    2≤∑i,use e (w i):=
  bridge_twice t side e w v traces irr cross other (side_chord t leafless e side cross other true) (side_chord t leafless e side cross other false)
#print axioms separating_twice
end WellNestedWordProblem.RelativeSurfaceMaps.CoreGraph

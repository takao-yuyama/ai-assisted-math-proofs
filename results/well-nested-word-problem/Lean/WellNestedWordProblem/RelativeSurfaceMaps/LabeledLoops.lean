import WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes
import WNSurfaceGraphReorient

namespace WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes
open MullerSchupp.GroupTree SimpleGraph WellNestedWordProblem.SurfaceGraph.Spanning WellNestedWordProblem.SurfaceGraph.Polygon
variable {V E B:Type} (src dst:E→V) (label:E→B)

theorem append_trace {u v w:V} {p q:Word E} (first:Trace src dst u p v) (second:Trace src dst v q w):
    Trace src dst u (p++q) w:=by
  induction first with
  | nil=>exact second
  | cons a p v tail ih=>exact .cons a _ _ (ih second)

theorem single_trace (d:Lit E):
    Trace src dst (initialEnd src dst d) [d] (initialEnd src dst (WellNestedWordProblem.SurfaceGraph.Polygon.flip d)):=
  .cons d [] _ (.nil _)

theorem reverse_trace {u v:V} {p:Word E} (walk:Trace src dst u p v):
    Trace src dst v (inverted p) u:=by
  induction walk with
  | nil=>exact .nil _
  | cons d p v tail ih=>
    rw [inverted,List.reverse_cons,List.map_append]
    have step:=single_trace src dst (WellNestedWordProblem.SurfaceGraph.Polygon.flip d)
    rw [flip_twice] at step
    exact append_trace src dst ih step

/-- The ambient values of all physical walks between two marked
vertices. This retains the route, and permits free cancellation. -/
def PathValues (u v:V):Set (FreeGroup B):={g | ∃p:Word E,Trace src dst u p v ∧ value (spelling (l:=label)) p=g}

theorem empty_path (u:V):(1:FreeGroup B)∈PathValues src dst label u u:=⟨[],.nil _,rfl⟩
theorem product_paths {u v w:V} {a b:FreeGroup B} (l:a∈PathValues src dst label u v) (r:b∈PathValues src dst label v w):
    a*b∈PathValues src dst label u w:=by
  obtain ⟨p,lp,rfl⟩:=l;obtain ⟨q,rq,rfl⟩:=r
  exact ⟨p++q,append_trace src dst lp rq,val_append ..⟩
theorem invert_path {u v:V} {g:FreeGroup B} (p:g∈PathValues src dst label u v):g⁻¹∈PathValues src dst label v u:=by
  obtain ⟨w,p,rfl⟩:=p
  exact ⟨inverted w,reverse_trace src dst p,inverted_value ..⟩

def loops (u:V):Subgroup (FreeGroup B) where
  carrier:=PathValues src dst label u u
  one_mem':=empty_path src dst label u
  mul_mem':=fun h k=>product_paths src dst label h k
  inv_mem':=fun h=>invert_path src dst label h

theorem gauge_path (t:Choice src dst) (v:V):gauge t (spelling (l:=label)) v∈PathValues src dst label t.tree.root v:=by
  classical
  by_cases root:v=t.tree.root
  · subst v;rw [gauge_root];exact empty_path ..
  let e:=t.bond v root
  have back:=gauge_path t (t.tree.parent v)
  have forward:spelling (l:=label) e∈PathValues src dst label (src e) (dst e):=
    ⟨[(e,true)],single_trace src dst (e,true),by simp [lit,signed]⟩
  rw [WellNestedWordProblem.SurfaceGraph.Spanning.gauge.eq_1,dite_eq_right root]
  rcases t.joins v root with f|r
  · change src e=t.tree.parent v ∧ dst e=v at f
    rw [ite_eq_left f.1]
    rw [f.1,f.2] at forward
    exact product_paths src dst label back forward
  · change src e=v ∧ dst e=t.tree.parent v at r
    have ne:src e≠t.tree.parent v:=by have:=t.tree.lower v root;rw [r.1];intro eq;rw [←eq] at this;omega
    rw [ite_eq_right ne]
    have step:=invert_path src dst label forward
    rw [r.1,r.2] at step
    exact product_paths src dst label back step
termination_by t.tree.height v
decreasing_by have:=t.tree.lower v (by assumption);omega

theorem loop_group (t:Choice src dst):(embedding (l:=label) t).range=loops src dst label t.tree.root:=by
  let φ:=embedding (l:=label) t
  apply le_antisymm
  · rw [←Subgroup.map_top,←FreeGroup.closure_range_of (NonTree t),MonoidHom.map_closure]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    let e:=i.val
    have step:spelling (l:=label) e∈PathValues src dst label (src e) (dst e):=
      ⟨[(e,true)],single_trace src dst (e,true),by simp [lit,signed]⟩
    rw [embedding,FreeGroup.lift_apply_of]
    exact product_paths src dst label (product_paths src dst label (gauge_path src dst label t _) step)
      (invert_path src dst label (gauge_path src dst label t _))
  · rintro g ⟨w,p,rfl⟩
    have eq:=trace_eval src dst t (spelling (l:=label)) p
    rw [gauge_root,one_mul,inv_one,mul_one] at eq
    refine ⟨value FreeGroup.of (contract t w),?_⟩
    change φ _=_
    rw [←eq,←val_map]
    apply congrArg (fun f=>value f _)
    funext i;exact FreeGroup.lift_apply_of ..

theorem change_base {u v:V} {a:FreeGroup B} (p:a∈PathValues src dst label u v):
    (loops src dst label v).map (MulAut.conj a).toMonoidHom=loops src dst label u:=by
  ext g
  constructor
  · rintro ⟨k,h,rfl⟩
    exact product_paths src dst label (product_paths src dst label p h) (invert_path src dst label p)
  · intro h
    refine ⟨a⁻¹*g*a,product_paths src dst label (product_paths src dst label (invert_path src dst label p) h) p,?_⟩
    change a*(a⁻¹*g*a)*a⁻¹=g
    group

#print axioms loop_group
#print axioms change_base
end WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes

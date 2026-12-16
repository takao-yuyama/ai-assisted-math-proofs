import WNSurfaceGraphAmbientSheets
import WNGraphPairRayPrefixes

namespace WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes
open MullerSchupp.GroupTree SimpleGraph WellNestedWordProblem.SurfaceGraph.Spanning WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.GraphPair.Whitehead
variable {V E B:Type} (src dst:E→V) (label:E→B)

/-- A lift of the signed letter word, preserving its letters in order. -/
def Route (u v:V) (w:Word B):Prop:=∃p:Word E,Trace src dst u p v ∧ rename label p=w

theorem Route.nil (v:V):Route src dst label v v []:=⟨[],.nil v,rfl⟩
theorem Route.pos (e:E) {v:V} {w:Word B} (r:Route src dst label (dst e) v w):
    Route src dst label (src e) v ((label e,true)::w):=by
  obtain ⟨p,h,rfl⟩:=r
  exact ⟨(e,true)::p,.cons (e,true) p v h,rfl⟩
theorem Route.neg (e:E) {v:V} {w:Word B} (r:Route src dst label (src e) v w):
    Route src dst label (dst e) v ((label e,false)::w):=by
  obtain ⟨p,h,rfl⟩:=r
  exact ⟨(e,false)::p,.cons (e,false) p v h,rfl⟩

theorem connected {u v:V} {w:Word B} (r:Route src dst label u v w):(links src dst).Reachable u v:=by
  have step (e:E):(links src dst).Reachable (src e) (dst e):=by
    by_cases eq:src e=dst e
    · rw [eq]
    · exact (show (links src dst).Adj (src e) (dst e) from ⟨eq,e,Or.inl ⟨rfl,rfl⟩⟩).reachable
  obtain ⟨p,path,rfl⟩:=r
  induction path with
  | nil=>exact .rfl
  | cons d p v tail ih=>
    rcases d with ⟨e,b⟩;cases b
    · exact (step e).symm.trans ih
    · exact (step e).trans ih

theorem spanning (base:V) (conn:(links src dst).Preconnected):∃t:Choice src dst,t.tree.root=base:=by
  let _ : Nonempty V:=⟨base⟩
  obtain ⟨T,sub,tree⟩:=(show (links src dst).Connected from ⟨conn⟩).exists_isTree_le
  let r:=WNPlane.TreeAction.rooted tree base
  have bond (v:V) (h:v≠r.root):∃e:E,(src e=r.parent v ∧ dst e=v) ∨ (src e=v ∧ dst e=r.parent v):=by
    have adj:T.Adj (r.parent v) v:=(WNPlane.TreeAction.parent_spec tree base v h).1.symm
    exact (sub adj).2
  exact ⟨⟨r,fun v h=>(bond v h).choose,fun v h=>(bond v h).choose_spec⟩,rfl⟩

theorem reads (t:Choice src dst) {u v:V} {w:Word B} (r:Route src dst label u v w):
    gauge t (spelling (l:=label)) u*eval w*(gauge t (spelling (l:=label)) v)⁻¹∈(embedding (l:=label) t).range:=by
  obtain ⟨p,trace,rfl⟩:=r
  have val:eval (rename label p)=value (spelling (l:=label)) p:=by
    have same (l:Word B):eval l=value FreeGroup.of l:=by
      have eq:WellNestedWordProblem.GraphPair.Whitehead.letter (E:=B)=lit FreeGroup.of:=by
        funext d;rcases d with ⟨b,k⟩;cases k <;> rfl
      change (l.map WellNestedWordProblem.GraphPair.Whitehead.letter).prod=(l.map (lit FreeGroup.of)).prod
      rw [eq]
    rw [same,rename_value];rfl
  rw [val,←trace_eval src dst t _ trace]
  let φ:=embedding (l:=label) t
  refine ⟨value FreeGroup.of (contract t p),?_⟩
  change φ (value FreeGroup.of (contract t p))=_
  rw [←val_map]
  apply congrArg (fun f=>value f (contract t p))
  funext i
  exact FreeGroup.lift_apply_of ..

#print axioms reads
end WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes

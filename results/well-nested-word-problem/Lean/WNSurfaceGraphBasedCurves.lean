import WNSurfaceGraphAmbientSheets
namespace WellNestedWordProblem.SurfaceGraph.Spanning
open WellNestedWordProblem.SurfaceGraph.Polygon
variable {V E D:Type} (src dst:E→V) (l:E→D) (c:Cluster src dst)
noncomputable def stem (u:c) := gauge (localTree src dst c) (spelling (l:=l∘Subtype.val)) u

theorem loop_realization (u:c) (w:Word E) (path:Trace src dst u.val w u.val) :
    ∃g:FreeGroup (Basis src dst c),
      embedding (l:=l∘Subtype.val) (localTree src dst c) g=
        stem src dst l c u*value (fun e=>FreeGroup.of (l e)) w*(stem src dst l c u)⁻¹ := by
  let inside:=fun a (h:a∈w)=>(trace_owner src dst path a h).trans u.property
  let lifted:=narrow {e|owns src dst e=c} w inside
  have restores:rename Subtype.val lifted=w:=broaden _ _ inside
  have route:=narrow_trace src dst c u u lifted (restores.symm ▸ path)
  let t:=localTree src dst c
  let y:=contract t lifted
  refine ⟨value FreeGroup.of y,?_⟩
  rw [←val_map]
  have gens: (embedding (l:=l∘Subtype.val) t)∘FreeGroup.of=fun e:NonTree t=>reduced t (spelling (l:=l∘Subtype.val)) e.val :=
    funext (fun _=>FreeGroup.lift_apply_of)
  rw [gens]
  change value _ (contract t lifted)=_
  rw [trace_eval _ _ t (spelling (l:=l∘Subtype.val)) route]
  have same:value (spelling (l:=l∘Subtype.val)) lifted=value (fun e=>FreeGroup.of (l e)) w := by
    rw [←restores]; exact (rename_value Subtype.val (fun e=>FreeGroup.of (l e)) lifted).symm
  rw [same]; rfl

end WellNestedWordProblem.SurfaceGraph.Spanning
#print axioms WellNestedWordProblem.SurfaceGraph.Spanning.loop_realization

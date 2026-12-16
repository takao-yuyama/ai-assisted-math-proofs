import WNSurfaceGraphSpineWalks
import WNSurfaceGraphBoundaryFusion
namespace WellNestedWordProblem.SurfaceGraph.Spanning
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Schreier
variable {V E H J:Type} [Group H] (src dst:E→V) (W:J→Word E) (start:J→V)
variable (paths:∀j,Trace src dst (start j) (W j) (start j))
def region (j:J) := component src dst (start j)
abbrev Rims (c:Cluster src dst) := {j:J // region src dst start j=c}

noncomputable def localTree (c:Cluster src dst) : Choice (nearEnd src dst c) (farEnd src dst c) :=
  (spans src dst c ⟨c.out,c.out_eq⟩).choose

noncomputable abbrev Basis (c:Cluster src dst) := NonTree (localTree src dst c)
def localWord (c:Cluster src dst) :=
  onPiece W (owns src dst) (region src dst start) (fun j=>trace_owner src dst (paths j)) c

noncomputable def chart (c:Cluster src dst) (j:Rims src dst start c) : Word (Basis src dst c) :=
  contract (localTree src dst c) (localWord src dst W start paths c j)

theorem chart_quadratic (once:Function.Bijective (letterAt W)) (c:Cluster src dst) :
    Function.Bijective (letterAt (chart src dst W start paths c)) :=
  contract_complete _ _ (onPiece_complete _ _ _ _ once c)

noncomputable def chartLabel (c:Cluster src dst) (f:E→H) (x:Basis src dst c) :=
  reduced (localTree src dst c) (f∘Subtype.val) x.val

theorem chart_value (c:Cluster src dst) (f:E→H) (j:Rims src dst start c) :
    Conjugate (value (chartLabel src dst c f) (chart src dst W start paths c j)) (value f (W j.val)) := by
  let u:c:=⟨start j.val,j.property⟩
  let l:=localWord src dst W start paths c j
  have restore:rename Subtype.val l=W j.val:=broaden _ _ (fun a h=>(trace_owner src dst (paths j.val) a h).trans j.property)
  have walk:=narrow_trace src dst c u u l (restore.symm ▸ paths j.val)
  refine ⟨gauge (localTree src dst c) (f∘Subtype.val) u,?_⟩
  change value _ (contract _ l)=_
  change value (fun x:NonTree (localTree src dst c)=>reduced (localTree src dst c) (f∘Subtype.val) x.val) (contract _ l)=_
  rw [trace_eval _ _ (localTree src dst c) (f∘Subtype.val) walk]
  have eq := onPiece_value W (owns src dst) (region src dst start) (fun j=>trace_owner src dst (paths j)) c f j
  change value (f∘Subtype.val) l=value f (W j.val) at eq
  rw [eq]

#print axioms chart_value
end WellNestedWordProblem.SurfaceGraph.Spanning

import WellNestedWordProblem.RelativeSurfaceMaps.LabeledLoops

namespace WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes
open MullerSchupp.GroupTree SimpleGraph WellNestedWordProblem.SurfaceGraph.Spanning WellNestedWordProblem.SurfaceGraph.Polygon
variable {V E B:Type} {src dst:E→V} (label:E→B)

/-- A leaf is specified by its unique incident geometric edge.
A loop can never satisfy these endpoint conditions. -/
structure Leaf (src dst:E→V) where
  vertex:V
  adjacent:V
  different:adjacent≠vertex
  edge:E
  ends:(src edge=vertex ∧ dst edge=adjacent) ∨ (src edge=adjacent ∧ dst edge=vertex)
  other:∀e,e≠edge→src e≠vertex ∧ dst e≠vertex

namespace Leaf
variable (L:Leaf src dst)
abbrev KeptV:={v:V // v≠L.vertex}
abbrev KeptE:={e:E // e≠L.edge}
def source (e:L.KeptE):L.KeptV:=⟨src e.val,(L.other e.val e.property).1⟩
def target (e:L.KeptE):L.KeptV:=⟨dst e.val,(L.other e.val e.property).2⟩
noncomputable def project (v:V):L.KeptV:=open Classical in if h:v=L.vertex then ⟨L.adjacent,L.different⟩ else ⟨v,h⟩
noncomputable def shift (v:V):FreeGroup B:=open Classical in
  if v=L.vertex then if src L.edge=L.vertex then FreeGroup.of (label L.edge) else (FreeGroup.of (label L.edge))⁻¹ else 1

abbrev paths:=PathValues L.source L.target (label∘Subtype.val)
private theorem outward (e:E):spelling (l:=label) e∈PathValues src dst label (src e) (dst e):=
  ⟨[(e,true)],single_trace src dst (e,true),by simp [lit,signed]⟩

theorem to_project (v:V):shift label L v∈PathValues src dst label v (L.project v).val:=by
  classical
  by_cases h:v=L.vertex
  · subst v
    rcases L.ends with ⟨l,r⟩|⟨l,r⟩
    · simpa [shift,project,l,r,spelling] using outward (src:=src) (dst:=dst) label L.edge
    · have ne:src L.edge≠L.vertex:=l ▸ L.different
      simpa [shift,project,ne,l,r,L.different,spelling] using invert_path src dst label (outward (src:=src) (dst:=dst) label L.edge)
  · simpa [shift,project,h] using empty_path src dst label v

private theorem project_edge (e:E):
    (shift label L (src e))⁻¹*spelling (l:=label) e*shift label L (dst e)∈
      paths label L (L.project (src e)) (L.project (dst e)):=by
  classical
  by_cases drop:e=L.edge
  · subst e
    rcases L.ends with ⟨l,r⟩|⟨l,r⟩
    · simpa [shift,project,l,r,L.different,spelling] using empty_path L.source L.target (label∘Subtype.val) (⟨L.adjacent,L.different⟩:L.KeptV)
    · simpa [shift,project,l,r,L.different,spelling] using empty_path L.source L.target (label∘Subtype.val) (⟨L.adjacent,L.different⟩:L.KeptV)
  · obtain ⟨l,r⟩:=L.other e drop
    simpa [shift,project,l,r,source,target,spelling] using
      outward (src:=L.source) (dst:=L.target) (label∘Subtype.val) (⟨e,drop⟩:L.KeptE)

theorem project_path {u v:V} {g:FreeGroup B} (h:g∈PathValues src dst label u v):
    (shift label L u)⁻¹*g*shift label L v∈paths label L (L.project u) (L.project v):=by
  obtain ⟨w,walk,rfl⟩:=h
  induction walk with
  | nil=>simpa using empty_path L.source L.target (label∘Subtype.val) _
  | cons d p v tail ih=>
    rcases d with ⟨e,b⟩
    have edge:=project_edge label L e
    cases b
    · have back:=invert_path L.source L.target (label∘Subtype.val) edge
      have all:=product_paths L.source L.target (label∘Subtype.val) back ih
      convert all using 1 <;> simp [lit,signed,initialEnd,WellNestedWordProblem.SurfaceGraph.Polygon.flip] <;> group
    · have all:=product_paths L.source L.target (label∘Subtype.val) edge ih
      convert all using 1 <;> simp [lit,signed,initialEnd,WellNestedWordProblem.SurfaceGraph.Polygon.flip] <;> group

theorem lift_path {u v:L.KeptV} {g:FreeGroup B} (h:g∈paths label L u v):g∈PathValues src dst label u.val v.val:=by
  obtain ⟨w,walk,rfl⟩:=h
  have lifted:Trace src dst u.val (rename Subtype.val w) v.val:=by
    induction walk with
    | nil=>exact .nil _
    | cons d p v tail ih=>
      rcases d with ⟨e,b⟩
      cases b
      · exact Trace.cons (src:=src) (dst:=dst) (e.val,false) (rename Subtype.val p) v.val ih
      · exact Trace.cons (src:=src) (dst:=dst) (e.val,true) (rename Subtype.val p) v.val ih
  exact ⟨rename Subtype.val w,lifted,rename_value ..⟩

theorem loops_pruned (v:V):
    (loops L.source L.target (label∘Subtype.val) (L.project v)).map (MulAut.conj (shift label L v)).toMonoidHom=
      loops src dst label v:=by
  ext g
  constructor
  · rintro ⟨k,h,rfl⟩
    have p:=to_project label L v
    exact product_paths src dst label (product_paths src dst label p (lift_path label L h)) (invert_path src dst label p)
  · intro h
    refine ⟨_,project_path label L h,?_⟩
    change _*(_⁻¹*g*_)*_⁻¹=g
    group

#print axioms loops_pruned
end Leaf
end WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes

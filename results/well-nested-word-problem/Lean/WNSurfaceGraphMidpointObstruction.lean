import WNSurfaceGraphMidpointStars
import WNSurfaceGraphImmersedObstruction
namespace WellNestedWordProblem.SurfaceGraph.Sewing.Midpoints
open WellNestedWordProblem.BassSerre WellNestedWordProblem.SurfaceGraph.Spanning WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceOrientation WellNestedWordProblem.SurfaceMCFG Cayley
open WellNestedMCFG TreeAdjoiningLanguages.MonoidWordMarking MullerSchupp.GrammarDifferences MullerSchupp.GroupTree
attribute [local instance] WNPlane.projectInstance
variable {I E U H T:Type} {X:I→Type} [Group H] {ev:T→H} {t:Rooted U}
variable (D:Datum X E) (ls:List E) (no:ls.Nodup) (all:∀e,e∈ls) (a:Action H U t) (φ:Core D ls→*H)
variable (v:I→U) (mid:E→U)
noncomputable abbrev locations := Sum.elim v mid

include no in
/-- A sewn surface immersed in the alternating Bass--Serre tree supplies
a closed surface subgroup. Every seam maps to two edges of this tree,
and at its cyclic midpoint its two neighbors must be distinct. -/
theorem closed_subgroup [Fintype E] [Finite (Vert X)] (oneEdge:E) (quad:Quadratic (vertexWords D ls))
    (live:∀e,¬IsOfFinOrder (φ (first D ls all e))) (root:v D.tree.tree.root=t.root)
    (faithful:Function.Injective (φ.comp (FreeGroup.lift ((names D ls all).vertex D.tree.tree.root))))
    (fixed:∀u (k:(diagram D ls all).localGroup u),a.act (φ (k:Core D ls)) (v u)=v u)
    (fixedMid:∀e (k:Subgroup.zpowers (first D ls all e)),a.act (φ (k:Core D ls)) (mid e)=mid e)
    (left:∀e,t.Adj (v (D.src e)) (mid e))
    (right:∀e,t.Adj (mid e) (a.act (φ (seam D ls all e)) (v (D.dst e))))
    (different:∀e,v (D.src e)≠a.act (φ (seam D ls all e)) (v (D.dst e)))
    (stars:∀i,AtStars D ls all a φ (locations v mid) (.inl i)) :
    ∃g,0<g ∧ ∃j:SurfaceMCFG.Cayley.Vertex g→*H,Function.Injective j := by
  let loc:=locations v mid
  let targets:=target D ls all a φ loc
    (fun u=>by cases u with | inl i=>exact fixed i | inr e=>exact fixedMid e)
    (by intro u w edge; cases edge with
        | enter e=>simpa [graph,loc,locations,act_one] using left e
        | escape e=>simpa [graph,loc,locations,act_one] using (left e).symm
        | leave e=>exact right e
        | return_ e=>
          have h:=a.edge (φ (seam D ls all e))⁻¹ (right e).symm
          simpa only [←act_mul,inv_mul_cancel,act_one,map_inv,graph,loc,locations,Sum.elim_inl,Sum.elim_inr] using h)
    (fun u=>by cases u with | inl i=>exact stars i | inr e=>exact mid_stars D ls all a φ loc fixed e (different e))
  have injective:=embedded D ls all φ targets (by simpa [targets,target,loc,locations] using root) faithful
  have infinite (e:E) : ¬IsOfFinOrder (first D ls all e) := by
    intro h
    obtain ⟨k,pos,hk⟩:=isOfFinOrder_iff_pow_eq_one.mp h
    exact live e (isOfFinOrder_iff_pow_eq_one.mpr ⟨k,pos,by rw [←map_pow,hk,map_one]⟩)
  obtain ⟨g,pos,f,j⟩:=sewn_surface D ls no all oneEdge (total_quadratic D _ ls no quad) infinite
  exact ⟨g,pos,φ.comp f,injective.comp j⟩

end WellNestedWordProblem.SurfaceGraph.Sewing.Midpoints
#print axioms WellNestedWordProblem.SurfaceGraph.Sewing.Midpoints.closed_subgroup

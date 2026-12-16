import WellNestedWordProblem.RelativeSurfaceMaps.LeafTrimming
import WellNestedWordProblem.RelativeSurfaceMaps.FiniteSchreierModel
import WellNestedWordProblem.RelativeSurfaceMaps.CoreValence
namespace WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes
open WellNestedWordProblem.SurfaceGraph.Spanning WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.GraphPair.Whitehead.Sheets
variable {V E B:Type} {src dst:E→V} {label:E→B} {H:Subgroup (FreeGroup B)}

theorem path_site (q:V→Sheet H)
    (edge:∀e,advance H (FreeGroup.of (label e)) (q (src e))=q (dst e))
    {u v:V} {g:FreeGroup B} (h:g∈PathValues src dst label u v):advance H g (q u)=q v:=by
  obtain ⟨w,walk,rfl⟩:=h
  induction walk with
  | nil=>exact advance_one H _
  | cons d p v tail ih=>
    rcases d with ⟨e,b⟩
    cases b
    · have eq:advance H (FreeGroup.of (label e))⁻¹ (q (dst e))=q (src e):=by
        rw [←edge,←advance_mul,mul_inv_cancel,advance_one]
      change advance H ((FreeGroup.of (label e))⁻¹*_) (q (dst e))=q v
      rw [advance_mul,eq];exact ih
    · change advance H (FreeGroup.of (label e)*_) (q (src e))=q v
      rw [advance_mul,edge];exact ih

/-- A finite folded labelled subgraph embedded in the right Schreier graph.
The offset records the ambient spelling of the path from H to its current base. -/
structure CoreModel (H:Subgroup (FreeGroup B)) where
  V:Type
  E:Type
  [finiteV:Finite V]
  [finiteE:Finite E]
  src:E→V
  dst:E→V
  label:E→B
  tree:Choice src dst
  folded:Folded src dst label
  site:V→Sheet H
  injective:Function.Injective site
  edge:∀e,advance H (FreeGroup.of (label e)) (site (src e))=site (dst e)
  offset:FreeGroup B
  base_site:site tree.tree.root=atSheet H offset
  image:(embedding (l:=label) tree).range.map (MulAut.conj offset).toMonoidHom=H

attribute [instance] CoreModel.finiteV CoreModel.finiteE
namespace CoreModel

theorem exists_initial [DecidableEq B] [Finite B] (fg:H.FG):Nonempty (CoreModel H):=by
  classical
  obtain ⟨r,_,t,rt,folded,eq,_⟩:=SchreierBall.realizes H fg 0
  exact ⟨{
    V:=SchreierBall.V H r,E:=SchreierBall.E H r,src:=SchreierBall.src H r,dst:=SchreierBall.dst H r,
    label:=SchreierBall.label H r,tree:=t,folded:=folded,site:=Subtype.val,injective:=Subtype.val_injective,
    edge:=fun _=>rfl,offset:=1,base_site:=by rw [rt];rfl,image:=by
      have idh:(MulAut.conj (1:FreeGroup B)).toMonoidHom=MonoidHom.id _:=MonoidHom.ext (fun g=>by change 1*g*1⁻¹=g;simp)
      rw [idh,Subgroup.map_id,eq]}⟩

variable (M:CoreModel H) (L:Leaf M.src M.dst)
private theorem connected_pruned:(links L.source L.target).Preconnected:=by
  have hit (v:L.KeptV):(links L.source L.target).Reachable (L.project M.tree.tree.root) v:=by
    have path:=L.project_path M.label (gauge_path M.src M.dst M.label M.tree v.val)
    obtain ⟨p,trace,_⟩:=path
    have end_eq:L.project v.val=v:=by
      classical
      apply Subtype.ext
      simp [Leaf.project,v.property]
    rw [end_eq] at trace
    exact connected _ _ (M.label∘Subtype.val) ⟨p,trace,rfl⟩
  exact fun u v=>(hit u).symm.trans (hit v)

noncomputable def trim:CoreModel H:=by
  classical
  let T:Choice L.source L.target:=(spanning L.source L.target (L.project M.tree.tree.root) (connected_pruned M L)).choose
  have rt:T.tree.root=L.project M.tree.tree.root:=(spanning L.source L.target _ (connected_pruned M L)).choose_spec
  let τ:=L.shift M.label M.tree.tree.root
  refine {
    V:=L.KeptV,E:=L.KeptE,src:=L.source,dst:=L.target,label:=M.label∘Subtype.val,tree:=T,folded:=?_,
    site:=M.site∘Subtype.val,injective:=M.injective.comp Subtype.val_injective,edge:=fun e=>M.edge e.val,
    offset:=M.offset*τ,base_site:=?_,image:=?_}
  · exact ⟨fun e f h s=>Subtype.ext (M.folded.outgoing e.val f.val h (congrArg Subtype.val s)),
      fun e f h s=>Subtype.ext (M.folded.incoming e.val f.val h (congrArg Subtype.val s))⟩
  · change M.site T.tree.root.val=_
    rw [rt,←path_site _ M.edge (L.to_project M.label M.tree.tree.root),M.base_site]
    rfl
  · rw [loop_group,rt]
    have hom:(MulAut.conj (M.offset*τ)).toMonoidHom=
        (MulAut.conj M.offset).toMonoidHom.comp (MulAut.conj τ).toMonoidHom:=by
      apply MonoidHom.ext;intro g;change (M.offset*τ)*g*(M.offset*τ)⁻¹=M.offset*(τ*g*τ⁻¹)*M.offset⁻¹;group
    rw [hom,←Subgroup.map_map,L.loops_pruned,←loop_group _ _ _ M.tree,M.image]

theorem trim_smaller:Nat.card (trim M L).V<Nat.card M.V:=by
  change Nat.card {v:M.V // v≠L.vertex}<Nat.card M.V
  exact Finite.card_subtype_lt (x:=L.vertex) (by simp)

#print axioms trim_smaller
end CoreModel
end WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes

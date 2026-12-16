import WellNestedWordProblem.MalnormalSpecialQuotients.BoundedTreeAction

/-! The bounded-orbit fixed vertex belongs to the specified
connected component of a forest. Its graph metric agrees
with the ambient simple-graph distance. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeCenter
open SimpleGraph
noncomputable section
variable {G V:Type} [Group G] [MulAction G V] (X:SimpleGraph V)

theorem distance_invariant (conn:X.Connected) (mv:∀g:G,∀{u v},X.Adj u v→X.Adj (g•u) (g•v)) (g:G) (u v:V):
    X.dist (g•u) (g•v)=X.dist u v:=by
  have short (g:G) (x y:V):X.dist (g•x) (g•y)≤X.dist x y:=by
    obtain ⟨p,len⟩:=(conn x y).exists_walk_length_eq_dist
    let f:X→g X:=⟨(g•·),fun e=>mv g e⟩
    exact (X.dist_le (p.map f)).trans_eq ((Walk.length_map _ _).trans len)
  exact le_antisymm (short ..) (by simpa only [inv_smul_smul] using short g⁻¹ (g•u) (g•v))

theorem induced_distance (T:X.ConnectedComponent) (x y:T):T.toSimpleGraph.dist x y=X.dist x.val y.val:=by
  classical
  obtain ⟨p,len⟩:=(T.connected_toSimpleGraph x y).exists_walk_length_eq_dist
  have low:X.dist x.val y.val≤T.toSimpleGraph.dist x y:=(X.dist_le (p.map T.toSimpleGraph_hom)).trans_eq ((Walk.length_map _ _).trans len)
  obtain ⟨w,dist⟩:=(ConnectedComponent.exact (x.property.trans y.property.symm)).exists_walk_length_eq_dist
  have inside (u:V) (hu:u∈w.support):u∈T.supp:=
    (ConnectedComponent.sound (show X.Reachable x.val u from ⟨w.takeUntil u hu⟩)).symm.trans x.property
  let p:=w.induce T.supp inside
  have same:p.length=w.length:=((Walk.length_map (Embedding.induce T.supp).toHom p).symm.trans
      (congrArg Walk.length (Walk.map_induce w inside)))
  exact le_antisymm ((T.toSimpleGraph.dist_le p).trans_eq (same.trans dist)) low

theorem fixed_in_component (forest:X.IsAcyclic) (mv:∀g:G,∀{u v},X.Adj u v→X.Adj (g•u) (g•v))
    (typed:∀g:G,∀v:V,¬X.Adj v (g•v)) (o:V) (B:Nat) (bound:∀g:G,X.dist o (g•o)≤B)
    (stable:∀g:G,X.Reachable o (g•o)):∃v,X.Reachable o v ∧ ∀g:G,g•v=v:=by
  let T:=X.connectedComponentMk o
  have keep (g:G) (x:T):g•x.val∈T:=by
    let f:X→g X:=⟨(g•·),fun e=>mv g e⟩
    obtain ⟨p⟩:=ConnectedComponent.exact (show X.connectedComponentMk o=X.connectedComponentMk x.val from x.property.symm)
    exact (ConnectedComponent.sound ((stable g).trans (show X.Reachable (g•o) (g•x.val) from ⟨p.map f⟩))).symm
  letI : MulAction G T:={
    smul g x:=⟨g•x.val,keep g x⟩
    one_smul x:=Subtype.ext (one_smul G x.val)
    mul_smul g h x:=Subtype.ext (mul_smul g h x.val) }
  let root:T:=⟨o,rfl⟩
  have actual (g:G) {x y:T} (e:T.toSimpleGraph.Adj x y):T.toSimpleGraph.Adj (g•x) (g•y):=mv g (show X.Adj x.val y.val from e)
  obtain ⟨x,fixed⟩:=bounded_fixed T.toSimpleGraph (forest.isTree_connectedComponent T)
      (distance_invariant T.toSimpleGraph T.connected_toSimpleGraph actual)
      (fun g v=>typed g v.val) root B (fun g=>(induced_distance X T root (g•root)).le.trans (bound g))
  exact ⟨x.val,ConnectedComponent.exact x.property.symm,fun g=>congrArg Subtype.val (fixed g)⟩

#print axioms fixed_in_component
end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeCenter

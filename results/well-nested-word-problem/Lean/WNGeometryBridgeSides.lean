import WNGeometryBridgeInterior

/-! An irreducible locally connected continuum has exactly a left
and a right component at any interior point, with a common endpoint
in their closures. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open Set
variable {X:Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [LocallyConnectedSpace X]

def punctureSide (a x:X):Set X:=connectedComponentIn ({x}:Set X)ᶜ a

omit [CompactSpace X] in
theorem puncture_side_closure [ConnectedSpace X] (a x:X) (ax:a≠x):
    closure (punctureSide a x)=insert x (punctureSide a x):=by
  let A:=punctureSide a x
  have aa:a∈A:=mem_connectedComponentIn ax
  have bound:closure A∩({x}:Set X)ᶜ⊆A:=by
    have inA:A⊆closure A∩({x}:Set X)ᶜ:=fun z hz=>⟨subset_closure hz,connectedComponentIn_subset _ _ hz⟩
    exact (isPreconnected_connectedComponentIn.subset_closure inA inter_subset_left).subset_connectedComponentIn
      (inA aa) inter_subset_right
  have land:x∈closure A:=by
    by_contra away
    have cl:IsClosed A:=closure_subset_iff_isClosed.mp (fun z h=>bound ⟨h,fun e=>away ((show z=x from e) ▸ h)⟩)
    have op:IsOpen A:=isClosed_singleton.isOpen_compl.connectedComponentIn
    have full:=IsClopen.eq_univ ⟨cl,op⟩ ⟨a,aa⟩
    exact away (subset_closure (full.symm ▸ mem_univ x))
  apply Subset.antisymm
  · intro z h; by_cases eq:z=x
    · exact Or.inl eq
    · exact Or.inr (bound ⟨h,eq⟩)
  · exact insert_subset land subset_closure

omit [T2Space X] [CompactSpace X] [LocallyConnectedSpace X] in
theorem subtype_bridge_minimal {p q:X} {K:Set X} (minimal:Minimal (Bridge p q) K):
    Minimal (Bridge (⟨p,minimal.prop.2.2.1⟩:K) ⟨q,minimal.prop.2.2.2⟩) univ:=by
  refine ⟨⟨isClosed_univ,?_,mem_univ _,mem_univ _⟩,?_⟩
  · exact isPreconnected_iff_preconnectedSpace.mp minimal.prop.2.1 |>.isPreconnected_univ
  · intro W hW _
    obtain ⟨wc,con,pu,qv⟩:=hW
    let F:=(Subtype.val:K→X) '' W
    have fc:IsClosed F:=minimal.prop.1.isClosedEmbedding_subtypeVal.isClosedMap _ wc
    have eq:F=K:=minimal.eq_of_le ⟨fc,con.image _ continuous_subtype_val.continuousOn,⟨_,pu,rfl⟩,⟨_,qv,rfl⟩⟩
      (by rintro _ ⟨k,_,rfl⟩; exact k.property)
    intro a _
    obtain ⟨z,wz,same⟩:a.val∈F:=eq.symm ▸ a.property
    exact (Subtype.ext same : z=a) ▸ wz

theorem minimal_separates (p q:X) (minimal:Minimal (Bridge p q) univ) (x:X) (xp:x≠p):
    q∉punctureSide p x:=by
  let D:=punctureSide p x
  have inside:p∈({x}:Set X)ᶜ:=xp.symm
  intro hit
  have points:({p,q}:Set X)⊆D:=by
    intro z hz; exact (show z=p ∨ z=q from hz).elim (fun e=>e.symm ▸ mem_connectedComponentIn inside) (fun e=>e.symm ▸ hit)
  obtain ⟨F,fc,c,within,sub⟩:=compact_connected_hull (isClosed_singleton.isOpen_compl.connectedComponentIn (x:=p))
    (isConnected_connectedComponentIn_iff.mpr inside) ((finite_singleton q).insert p).isCompact points
  have eq:F=univ:=minimal.eq_of_le ⟨fc.isClosed,c.2,interior_subset (within (by simp)),interior_subset (within (by simp))⟩ (subset_univ _)
  exact connectedComponentIn_subset _ _ (sub (eq.symm ▸ mem_univ x)) rfl

theorem bridge_sides [ConnectedSpace X] (p q:X) (minimal:Minimal (Bridge p q) univ) (x:X):
    let L:=punctureSide p x; let R:=punctureSide q x
    Disjoint L R ∧ L∪R=({x}:Set X)ᶜ ∧
      IsPreconnected (insert x L) ∧ IsPreconnected (insert x R) ∧
      p∈insert x L ∧ q∈insert x R:=by
  let L:=punctureSide p x; let R:=punctureSide q x
  have piece (a:X):IsClosed (insert x (punctureSide a x)) ∧ IsPreconnected (insert x (punctureSide a x)) ∧ a∈insert x (punctureSide a x):=by
    by_cases eq:a=x
    · subst a; have empty:punctureSide x x=∅:=connectedComponentIn_eq_empty (by simp)
      rw [empty,insert_empty_eq]; exact ⟨isClosed_singleton,isPreconnected_singleton,rfl⟩
    · rw [←puncture_side_closure a x eq]
      exact ⟨isClosed_closure,isPreconnected_connectedComponentIn.closure,subset_closure (mem_connectedComponentIn eq)⟩
  have dis:Disjoint L R:=by
    apply disjoint_left.mpr; intro z zl zr
    have eq:L=R:=(connectedComponentIn_eq zl).trans (connectedComponentIn_eq zr).symm
    have px:p≠x:=by
      intro e; have em:L=∅:=connectedComponentIn_eq_empty (show p∉({x}:Set X)ᶜ from fun h=>h e); rw [em] at zl; exact zl
    have qx:q≠x:=by
      intro e; have em:R=∅:=connectedComponentIn_eq_empty (show q∉({x}:Set X)ᶜ from fun h=>h e); rw [em] at zr; exact zr
    exact minimal_separates p q minimal x px.symm (by change q∈L; rw [eq]; exact mem_connectedComponentIn qx)
  have total:insert x L∪insert x R=univ:=minimal.eq_of_le
    ⟨(piece p).1.union (piece q).1,IsPreconnected.union x (Or.inl rfl) (Or.inl rfl) (piece p).2.1 (piece q).2.1,
      Or.inl (piece p).2.2,Or.inr (piece q).2.2⟩ (subset_univ _)
  refine ⟨dis,Subset.antisymm (union_subset (connectedComponentIn_subset ..) (connectedComponentIn_subset ..)) ?_,
    (piece p).2.1,(piece q).2.1,(piece p).2.2,(piece q).2.2⟩
  intro z hx; have k:z∈insert x L∪insert x R:=total.symm ▸ mem_univ z
  exact k.elim (fun l=>Or.inl (l.resolve_left hx)) (fun r=>Or.inr (r.resolve_left hx))

#print axioms bridge_sides
end WellNestedWordProblem.Geometry.RayBoundary

import WNGeometryConicalCut

/-! In a connected space a closed piece attached along two points is
either connected or splits into exactly two closed connected pieces,
one attached at each point. No local connectivity is needed. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open Set
variable {X:Type} [TopologicalSpace X] [ConnectedSpace X]

private theorem boundary_of_piece {L R D E:Set X} {p q:X} (cL:IsClosed L) (cD:IsClosed D) (cE:IsClosed E)
    (all:R∪L=univ) (seam:R∩L={p,q}) (de:D∪E=R) (dis:Disjoint D E) (dn:D.Nonempty):
    p∈D ∨ q∈D:=by
  by_contra! away
  have cover:(univ:Set X)⊆D∪(E∪L):=by rw [←union_assoc,de,all]
  have pL:p∈L:=(show p∈R∩L from seam ▸ (by simp : p∈({p,q}:Set X))).2
  obtain ⟨x,_,xd,xe|xl⟩:=isPreconnected_closed_iff.mp (isPreconnected_univ (α:=X)) D (E∪L) cD (cE.union cL) cover
    (by simpa using dn) ⟨p,mem_univ _,Or.inr pL⟩
  · exact Set.disjoint_left.mp dis xd xe
  · have xR:x∈R:=de ▸ Or.inl xd
    have eq:x=p ∨ x=q:=show x∈({p,q}:Set X) from seam ▸ (show x∈R∩L from ⟨xR,xl⟩)
    exact eq.elim (fun e=>away.1 (e ▸ xd)) (fun e=>away.2 (e ▸ xd))

private theorem side_connected_at {L R D E:Set X} {p q:X} (cL:IsClosed L) (cD:IsClosed D) (cE:IsClosed E)
    (all:R∪L=univ) (seam:R∩L={p,q}) (de:D∪E=R) (dis:Disjoint D E) (pd:p∈D) (qe:q∈E):IsPreconnected D:=by
  have total:D∪(E∪L)=univ:=by rw [←union_assoc,de,all]
  have only:D∩(E∪L)={p}:=by
    ext x;constructor
    · rintro ⟨xd,xe|xl⟩
      · exact (Set.disjoint_left.mp dis xd xe).elim
      · have xR:x∈R:=de ▸ Or.inl xd
        have eq:x=p ∨ x=q:=show x∈({p,q}:Set X) from seam ▸ (show x∈R∩L from ⟨xR,xl⟩)
        exact eq.resolve_right (fun e=>Set.disjoint_left.mp dis (e ▸ xd) qe)
    · intro hx
      have e:x=p:=hx
      subst x
      have pL:p∈L:=(show p∈R∩L from seam ▸ (by simp : p∈({p,q}:Set X))).2
      exact ⟨pd,Or.inr pL⟩
  exact connected_singleton_side D (E∪L) p cD (cE.union cL) total only

theorem two_seam_decomposition (R L:Set X) (p q:X) (cR:IsClosed R) (cL:IsClosed L)
    (all:R∪L=univ) (seam:R∩L={p,q}) (cut:¬IsPreconnected R):
    ∃D E:Set X,IsClosed D ∧ IsClosed E ∧ Disjoint D E ∧ D∪E=R ∧ p∈D ∧ q∈E ∧ IsPreconnected D ∧ IsPreconnected E:=by
  classical
  rw [isPreconnected_closed_iff] at cut;push Not at cut
  obtain ⟨u,v,cu,cv,cover,un,vn,apart⟩:=cut
  let D:=R∩u;let E:=R∩v
  have de:D∪E=R:=by ext x;exact ⟨fun h=>h.elim And.left And.left,fun h=>(cover h).elim (fun hu=>Or.inl ⟨h,hu⟩) (fun hv=>Or.inr ⟨h,hv⟩)⟩
  have dis:Disjoint D E:=Set.disjoint_left.mpr (fun x hd he=>notMem_empty x (apart ▸ (show x∈R∩(u∩v) from ⟨hd.1,hd.2,he.2⟩)))
  have cD:=cR.inter cu;have cE:=cR.inter cv
  have d:=boundary_of_piece cL cD cE all seam de dis un
  have ed:E∪D=R:=(union_comm ..).trans de
  have e:=boundary_of_piece cL cE cD all seam ed dis.symm vn
  have swap:R∩L={q,p}:=seam.trans (pair_comm ..)
  rcases d with dp|dq
  · have eq:=e.resolve_left (fun ep=>Set.disjoint_left.mp dis dp ep)
    exact ⟨D,E,cD,cE,dis,de,dp,eq,side_connected_at cL cD cE all seam de dis dp eq,
      side_connected_at cL cE cD all swap ed dis.symm eq dp⟩
  · have ep:=e.resolve_right (fun eq=>Set.disjoint_left.mp dis dq eq)
    exact ⟨E,D,cE,cD,dis.symm,ed,ep,dq,side_connected_at cL cE cD all seam ed dis.symm ep dq,
      side_connected_at cL cD cE all swap de dis dq ep⟩

#print axioms two_seam_decomposition
end WellNestedWordProblem.Geometry.RayBoundary

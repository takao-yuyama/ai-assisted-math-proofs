import WNGeometryCrossingCorners

/-! Closed conducting pieces for a crossing of two cut pairs, and
subdivision of any one such piece at an additional cut-pair point. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open Set
variable {X:Type} [TopologicalSpace X]

structure ClosedCut (p q a b:X) where
  left:Set X
  right:Set X
  leftClosed:IsClosed left
  rightClosed:IsClosed right
  leftConnected:IsConnected left
  rightConnected:IsConnected right
  cover:left∪right=univ
  seam:left∩right={p,q}
  aLeft:a∈left
  aOutside:a∉right
  bRight:b∈right
  bOutside:b∉left

noncomputable def closedCutOfCrossing {p q a b:X} (dis:Disjoint ({a,b}:Set X) {p,q})
    (two:TwoSides p q a b)
    (ends:∀u∈({p,q}:Set X)ᶜ,p∈closure (connectedComponentIn ({p,q}:Set X)ᶜ u) ∧ q∈closure (connectedComponentIn ({p,q}:Set X)ᶜ u)) :
    ClosedCut p q a b := by
  classical
  let P:=({p,q}:Set X)
  let A:=connectedComponentIn Pᶜ a; let B:=connectedComponentIn Pᶜ b
  have an:a∈Pᶜ:=Set.disjoint_left.mp dis (by simp)
  have bn:b∈Pᶜ:=Set.disjoint_left.mp dis (by simp)
  have aa:a∈A:=mem_connectedComponentIn an
  have bb:b∈B:=mem_connectedComponentIn bn
  have dj:Disjoint A B:=Set.disjoint_left.mpr (fun z za zb=>two.1 ((connectedComponentIn_eq za).trans (connectedComponentIn_eq zb).symm ▸ bb))
  have ac:closure A=A∪P:=closed_component an (ends _ an)
  have bc:closure B=B∪P:=closed_component bn (ends _ bn)
  refine ⟨closure A,closure B,isClosed_closure,isClosed_closure,⟨⟨a,subset_closure aa⟩,isPreconnected_connectedComponentIn.closure⟩,
    ⟨⟨b,subset_closure bb⟩,isPreconnected_connectedComponentIn.closure⟩,?_,?_,subset_closure aa,?_,subset_closure bb,?_⟩
  · rw [ac,bc]; ext z
    constructor
    · exact fun _=>mem_univ _
    · intro _; by_cases h:z∈P
      · exact Or.inl (Or.inr h)
      · have k:z∈A∪B:=two.2 ▸ h
        exact k.elim (fun l=>Or.inl (Or.inl l)) (fun r=>Or.inr (Or.inl r))
  · rw [ac,bc]; ext z; constructor
    · intro h; by_contra miss
      exact Set.disjoint_left.mp dj (h.1.resolve_right miss) (h.2.resolve_right miss)
    · exact fun h=>⟨Or.inr h,Or.inr h⟩
  · rw [bc]; exact fun h=>Set.disjoint_left.mp dj aa (h.resolve_right an)
  · rw [ac]; exact fun h=>Set.disjoint_left.mp dj (h.resolve_right bn) bb

/-- A cut with one pole inside a closed connected piece and the other
outside subdivides this piece into two continua meeting at that pole. -/
theorem refine_piece {p q a b:X} (C:ClosedCut p q a b) {U:Set X} (closed:IsClosed U)
    (joined:IsPreconnected U) (pin:p∈U) (outside:q∉U) :
    let L:=U∩C.left; let R:=U∩C.right
    IsClosed L ∧ IsClosed R ∧ IsConnected L ∧ IsConnected R ∧ L∪R=U ∧ L∩R={p} := by
  let L:=U∩C.left; let R:=U∩C.right
  have total:L∪R=U:=by dsimp [L,R]; rw [←inter_union_distrib_left,C.cover,inter_univ]
  have seam:L∩R={p}:=by
    ext z; constructor
    · intro h
      have k:z∈({p,q}:Set X):=C.seam ▸ (show z∈C.left∩C.right from ⟨h.1.2,h.2.2⟩)
      rcases (show z=p ∨ z=q from k) with e|e; exact e; exact (outside (e ▸ h.1.1)).elim
    · intro eq; change z=p at eq; subst z; have k:p∈C.left∩C.right:=C.seam.symm ▸ (show p∈({p,q}:Set X) by simp)
      exact ⟨⟨pin,k.1⟩,⟨pin,k.2⟩⟩
  have atP:p∈L∩R:=seam.symm ▸ (show p∈({p}:Set X) by simp)
  have lc:IsClosed L:=closed.inter C.leftClosed; have rc:IsClosed R:=closed.inter C.rightClosed
  refine ⟨lc,rc,⟨⟨p,atP.1⟩,leaf_piece p lc rc seam.subset atP.1 (total.symm ▸ joined)⟩,?_,total,seam⟩
  refine ⟨⟨p,atP.2⟩,leaf_piece p rc lc ?_ atP.2 ?_⟩
  · rw [inter_comm]; exact seam.subset
  · rw [union_comm,total]; exact joined

def ClosedCut.swapPoles {p q a b:X} (C:ClosedCut p q a b):ClosedCut q p a b:=
  { C with seam:=C.seam.trans (by ext z; change (z=p ∨ z=q) ↔ z=q ∨ z=p; exact or_comm) }

/-- The four pieces of the cyclic order p,a,q,b cover the whole boundary;
adjacent pieces meet precisely at the labelled point, and opposite ones
are disjoint. -/
theorem crossing_quadrilateral {p q a b:X} (C:ClosedCut p q a b) (D:ClosedCut a b p q) :
    let A:=C.left∩D.left; let B:=C.left∩D.right
    let E:=C.right∩D.right; let F:=C.right∩D.left
    IsConnected A ∧ IsConnected B ∧ IsConnected E ∧ IsConnected F ∧
      (A∪B)∪(E∪F)=univ ∧ A∩B={a} ∧ B∩E={q} ∧ E∩F={b} ∧ F∩A={p} ∧
      Disjoint A E ∧ Disjoint B F := by
  obtain ⟨_,_,aC,bC,ab,acap⟩:=refine_piece D C.leftClosed C.leftConnected.2 C.aLeft C.bOutside
  obtain ⟨_,_,fC,eC,fe,fcap⟩:=refine_piece D.swapPoles C.rightClosed C.rightConnected.2 C.bRight C.aOutside
  obtain ⟨_,_,_,_,_,pcap⟩:=refine_piece C D.leftClosed D.leftConnected.2 D.aLeft D.bOutside
  obtain ⟨_,_,_,_,_,qcap⟩:=refine_piece C.swapPoles D.rightClosed D.rightConnected.2 D.bRight D.aOutside
  change (C.right∩D.left) ∪ (C.right∩D.right)=C.right at fe
  change (D.right∩C.left) ∩ (D.right∩C.right)={q} at qcap
  refine ⟨aC,bC,eC,fC,?_,acap,?_,?_,?_,?_,?_⟩
  · rw [ab,union_comm (C.right∩D.right),fe,C.cover]
  · simpa only [inter_comm D.right C.left,inter_comm D.right C.right] using qcap
  · exact (inter_comm ..).trans fcap
  · simpa only [inter_comm D.left C.right,inter_comm D.left C.left] using (inter_comm _ _).trans pcap
  all_goals
    apply Set.disjoint_left.mpr
    intro z h k
    have cs:z∈({p,q}:Set X):=C.seam ▸ (show z∈C.left∩C.right from ⟨h.1,k.1⟩)
    have ds:z∈D.left∩D.right:=by first | exact ⟨h.2,k.2⟩ | exact ⟨k.2,h.2⟩
    rcases (show z=p ∨ z=q from cs) with rfl|rfl
    · exact D.aOutside ds.2
    · exact D.bOutside ds.1

#print axioms closedCutOfCrossing
#print axioms refine_piece
#print axioms crossing_quadrilateral
end WellNestedWordProblem.Geometry.RayBoundary

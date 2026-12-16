import WNGeometryCyclicPieces
import WNGeometryRationalNoncut

/-! For two crossing pairs of non-cut points, each mixed pair is again
a cut pair. The witness consists of the corresponding corner and the
union of the remaining three corners. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open Set
variable {X:Type} [TopologicalSpace X]

theorem closed_seam_cut {Z A B:Set X} (ac:IsClosed A) (bc:IsClosed B)
    (cover:A∪B=univ) (seam:A∩B=Z) (a:(A \ Z).Nonempty) (b:(B \ Z).Nonempty) : ¬IsPreconnected Zᶜ := by
  rintro con
  obtain ⟨x,xa,xz⟩:=a; obtain ⟨y,yb,yz⟩:=b
  obtain ⟨z,notZ,inA,inB⟩:=isPreconnected_closed_iff.mp con A B ac bc
    (fun u _=>cover.symm ▸ mem_univ u) ⟨x,xz,xa⟩ ⟨y,yz,yb⟩
  exact notZ (seam ▸ (show z∈A∩B from ⟨inA,inB⟩))

theorem adjacent_cut {p q a b:X} (C:ClosedCut p q a b) (D:ClosedCut a b p q)
    (openCorner:((C.left∩D.left) \ {p,a}).Nonempty) : ¬IsPreconnected ({p,a}:Set X)ᶜ := by
  let A:=C.left∩D.left; let B:=(C.left∩D.right)∪C.right
  have cover:A∪B=univ:=by
    dsimp [A,B]; rw [←union_assoc,←inter_union_distrib_left,D.cover,inter_univ,C.cover]
  have seam:A∩B={p,a}:=by
    ext z; constructor
    · rintro ⟨⟨c,d⟩,other⟩
      rcases other with h|h
      · have ds:z∈({a,b}:Set X):=D.seam ▸ (show z∈D.left∩D.right from ⟨d,h.2⟩)
        rcases (show z=a ∨ z=b from ds) with eq|eq; exact Or.inr eq; exact (C.bOutside (eq ▸ c)).elim
      · have cs:z∈({p,q}:Set X):=C.seam ▸ (show z∈C.left∩C.right from ⟨c,h⟩)
        rcases (show z=p ∨ z=q from cs) with eq|eq; exact Or.inl eq; exact (D.bOutside (eq ▸ d)).elim
    · intro m; rcases (show z=p ∨ z=a from m) with eq|eq
      · subst z; have cs:p∈C.left∩C.right:=C.seam.symm ▸ (show p∈({p,q}:Set X) by simp)
        exact ⟨⟨cs.1,D.aLeft⟩,Or.inr cs.2⟩
      · subst z; have ds:a∈D.left∩D.right:=D.seam.symm ▸ (show a∈({a,b}:Set X) by simp)
        exact ⟨⟨C.aLeft,ds.1⟩,Or.inl ⟨C.aLeft,ds.2⟩⟩
  apply closed_seam_cut (C.leftClosed.inter D.leftClosed) ((C.leftClosed.inter D.rightClosed).union C.rightClosed) cover seam openCorner
  have cs:q∈C.left∩C.right:=C.seam.symm ▸ (show q∈({p,q}:Set X) by simp)
  refine ⟨q,Or.inr cs.2,?_⟩
  rintro (eq|eq)
  · exact D.bOutside (eq.symm ▸ D.aLeft)
  · exact C.aOutside ((show q=a from eq) ▸ cs.2)

theorem mixed_pair_cut [LocallyConnectedSpace X] [T1Space X] {p q a b:X}
    (dis:Disjoint ({a,b}:Set X) {p,q}) (pq:p≠q) (ab:a≠b)
    (left:TwoSides p q a b) (right:TwoSides a b p q)
    (pOk:IsPreconnected ({p}:Set X)ᶜ) (qOk:IsPreconnected ({q}:Set X)ᶜ)
    (aOk:IsPreconnected ({a}:Set X)ᶜ) (bOk:IsPreconnected ({b}:Set X)ᶜ) :
    ¬IsPreconnected ({p,a}:Set X)ᶜ := by
  let l:=mixed_component_lands pq pOk qOk
  let r:=mixed_component_lands ab aOk bOk
  let C:=closedCutOfCrossing dis left l
  let D:=closedCutOfCrossing dis.symm right r
  apply adjacent_cut C D
  obtain ⟨z,one,two⟩:=four_open_corners dis l a (by simp) p (by simp)
  have zone:z∈({p,q}:Set X)ᶜ:=connectedComponentIn_subset _ _ one
  have ztwo:z∈({a,b}:Set X)ᶜ:=connectedComponentIn_subset _ _ two
  exact ⟨z,⟨subset_closure one,subset_closure two⟩,fun hx=>(show z=p ∨ z=a from hx).elim
    (fun eq=>zone (Or.inl eq)) (fun eq=>ztwo (Or.inl eq))⟩

#print axioms mixed_pair_cut
end WellNestedWordProblem.Geometry.RayBoundary

import WNGeometryRationalCutRelation
import WNGeometryCrossingCorners
import Mathlib.Topology.Separation.Regular

/-! The rational-cut relation is closed, and each class is an intersection
of closed singleton-cut sides. This gives a monotone compact quotient. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open Set Topology
variable {X:Type} [TopologicalSpace X] [ConnectedSpace X]

private noncomputable def between:ℚ↪oℚ:=by
  let _ : Nonempty (Ioo (0:ℚ) 1):=(nonempty_Ioo.mpr (by norm_num)).to_subtype
  exact (Classical.choice (Order.embedding_from_countable_to_dense ℚ (Ioo (0:ℚ) 1))).trans (OrderEmbedding.subtype _)

private theorem between_bounds (i:ℚ):0<between i ∧ between i<1:=by
  let _ : Nonempty (Ioo (0:ℚ) 1):=(nonempty_Ioo.mpr (by norm_num)).to_subtype
  exact (Classical.choice (Order.embedding_from_countable_to_dense ℚ (Ioo (0:ℚ) 1)) i).property

theorem RationalCuts.rectangle {x y:X} (a:RationalCuts x y) (b c:X)
    (bl:b∈(a.side 0).rightᶜ) (cr:c∈(a.side 1).leftᶜ):Nonempty (RationalCuts b c):=by
  refine ⟨a.restrictTo between b c (fun i=>(a.nested (between_bounds i).1).le bl) ?_⟩
  intro i cc
  apply cr
  have sub:(a.side (between i)).left⊆(a.side 1).left:=by
    rw [←(a.side (between i)).closure_side,←(a.side 1).closure_side]
    exact closure_mono (a.nested (between_bounds i).2).le
  exact sub cc

theorem rational_cut_closed:IsClosed {p:X×X | (rationalCutSetoid X).r p.1 p.2}:=by
  classical
  rw [←isOpen_compl_iff,isOpen_iff_forall_mem_open]
  rintro ⟨x,y⟩ out
  obtain ⟨a⟩:Nonempty (RationalCuts x y):=not_isEmpty_iff.mp out
  let O:=(a.side 0).rightᶜ ×ˢ (a.side 1).leftᶜ
  refine ⟨O,?_,(a.side 0).rightClosed.isOpen_compl.prod (a.side 1).leftClosed.isOpen_compl,a.left 0,a.right 1⟩
  intro p hp empty;exact empty.false (a.rectangle p.1 p.2 hp.1 hp.2).some

def rationalCutClass (x:X):Set X:={y | (rationalCutSetoid X).r x y}

theorem rational_class_closed (x:X):IsClosed (rationalCutClass x):=
  rational_cut_closed.preimage (continuous_const.prodMk continuous_id : Continuous (fun y:X=>(x,y)))

private theorem cut_guard (x y:X) (out:y∉rationalCutClass x):∃(p:X)(A:SingletonCut p),
    rationalCutClass x⊆A.left ∧ y∉A.left:=by
  classical
  obtain ⟨a⟩:Nonempty (RationalCuts x y):=not_isEmpty_iff.mp out
  refine ⟨a.point 1,a.side 1,?_,a.right 1⟩
  intro c rel;by_contra cr
  exact rel.false (a.rectangle x c (a.left 0) cr).some

omit [ConnectedSpace X] in
theorem SingletonCut.inter_preconnected {p:X} (A:SingletonCut p) (S:Set X) (sc:IsClosed S)
    (co:IsPreconnected S):IsPreconnected (S∩A.left):=by
  classical
  let L:=S∩A.left;let R:=S∩A.right
  have cov:L∪R=S:=by rw [←inter_union_distrib_left,A.cover,inter_univ]
  by_cases ps:p∈S
  · have pA:p∈A.left∩A.right:=A.seam ▸ mem_singleton _
    exact leaf_piece p (sc.inter A.leftClosed) (sc.inter A.rightClosed)
      (fun v h=>A.seam ▸ (show v∈A.left∩A.right from ⟨h.1.2,h.2.2⟩)) ⟨ps,pA.1⟩ (show IsPreconnected (L∪R) from cov.symm ▸ co)
  · have dis:S∩(A.left∩A.right)=∅:=by rw [A.seam];exact Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_singleton_right.mpr ps)
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp co _ _ A.leftClosed A.rightClosed
        (A.cover ▸ subset_univ _) dis with l|r
    · rwa [inter_eq_left.mpr l]
    · have e:S∩A.left=∅:=eq_empty_iff_forall_notMem.mpr (fun v h=>notMem_empty v
        (dis ▸ (show v∈S∩(A.left∩A.right) from ⟨h.1,h.2,r h.1⟩)))
      rw [e];exact isPreconnected_empty

theorem rational_class_connected [CompactSpace X] [T2Space X] (x:X):IsConnected (rationalCutClass x):=by
  classical
  let F:=rationalCutClass x
  have xf:x∈F:=(rationalCutSetoid X).refl x
  refine ⟨⟨x,xf⟩,?_⟩
  let J:={v:X // v∉F}
  choose p A incl miss using (fun j:J=>cut_guard x j.val j.2)
  let S (t:Finset J):Set X:=⋂j∈t,(A j).left
  have cl (t:Finset J):IsClosed (S t):=isClosed_iInter (fun j=>isClosed_iInter (fun _=>(A j).leftClosed))
  have co (t:Finset J):IsPreconnected (S t):=by
    induction t using Finset.induction_on with
    | empty => simpa [S] using (isPreconnected_univ:IsPreconnected (univ:Set X))
    | insert j t _ ih =>
      have e:S (insert j t)=S t∩(A j).left:=by simp [S,inter_comm]
      rw [e];exact SingletonCut.inter_preconnected _ _ (cl t) ih
  have inside (t:Finset J):F⊆S t:=fun y hy=>mem_iInter₂.mpr (fun j _=>incl j hy)
  have all:(⋂t,S t)=F:=by
    apply Subset.antisymm _ (subset_iInter inside)
    intro v h;by_contra out
    let j:J:=⟨v,out⟩
    exact miss j (mem_iInter₂.mp (mem_iInter.mp h {j}) j (Finset.mem_singleton_self _))
  have dir:Directed (·⊇·) S:=by
    intro s t
    exact ⟨s∪t,fun _ h=>mem_iInter₂.mpr (fun j hj=>mem_iInter₂.mp h j (Finset.mem_union_left _ hj)),
      fun _ h=>mem_iInter₂.mpr (fun j hj=>mem_iInter₂.mp h j (Finset.mem_union_right _ hj))⟩
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed (rational_class_closed x)]
  intro a b ca cb cover dis
  obtain ⟨u,v,uo,vo,au,bv,apart⟩:=normal_separation ca cb dis
  obtain ⟨t,sub⟩:=exists_subset_nhds_of_isCompact dir (fun t=>(cl t).isCompact)
    (mem_nhdsSet_iff_exists.mpr ⟨u∪v,uo.union vo,all ▸ cover.trans (union_subset_union au bv),Subset.rfl⟩)
  have emp:S t∩(u∩v)=∅:=by rw [apart.inter_eq,inter_empty]
  rcases isPreconnected_iff_subset_of_disjoint.mp (co t) _ _ uo vo sub emp with l|r
  · exact Or.inl (Disjoint.left_le_of_le_sup_right cover (apart.mono ((inside t).trans l) bv))
  · exact Or.inr (Disjoint.left_le_of_le_sup_right (by rwa [union_comm] at cover) (apart.symm.mono ((inside t).trans r) au))

#print axioms rational_cut_closed
#print axioms rational_class_connected
end WellNestedWordProblem.Geometry.RayBoundary

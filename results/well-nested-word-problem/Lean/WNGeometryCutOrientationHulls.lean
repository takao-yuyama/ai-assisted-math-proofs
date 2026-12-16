import WNGeometryRationalCutTopology

/-! Consistent orientations of closed singleton-cut sides have actual
realization sets in the original continuum, including orientations
outside a principal component. Their coordinatewise medians are
consistent as well. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open Set
variable {X I:Type} [TopologicalSpace X] [ConnectedSpace X]

theorem SingletonCut.side_subset_of_avoiding {p:X} (A:SingletonCut p) (K:Set X)
    (connected:IsPreconnected K) (away:p∉K) (hit:(K∩A.left).Nonempty):K⊆A.left:=by
  have empty:K∩(A.left∩A.right)=∅:=by rw [A.seam];exact Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_singleton_right.mpr away)
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp connected _ _ A.leftClosed A.rightClosed (A.cover ▸ subset_univ _) empty with l|r
  · exact l
  · obtain ⟨u,uk,ul⟩:=hit
    exact False.elim (notMem_empty u (empty ▸ (show u∈K∩(A.left∩A.right) from ⟨uk,ul,r uk⟩)))

theorem singleton_sides_helly [CompactSpace X] {p:I→X} (A:(i:I)→SingletonCut (p i))
    (meet:∀i j,((A i).left∩(A j).left).Nonempty):(⋂i,(A i).left).Nonempty:=by
  classical
  apply CompactSpace.iInter_nonempty (fun i=>(A i).leftClosed)
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s _ ih =>
    have pin:p i∈(A i).left∩(A i).right:=(A i).seam ▸ mem_singleton _
    by_cases every:∀j∈s,p i∈(A j).left
    · exact ⟨p i,mem_iInter₂.mpr (fun j hj=>by rcases Finset.mem_insert.mp hj with rfl|mem;exact pin.1;exact every j mem)⟩
    · push Not at every
      obtain ⟨j,js,away⟩:=every
      have inner:=(A i).side_subset_of_avoiding (A j).left
        (connected_singleton_side (A j).left (A j).right (p j) (A j).leftClosed (A j).rightClosed (A j).cover (A j).seam)
        away (meet j i)
      obtain ⟨u,keep⟩:=ih
      refine ⟨u,mem_iInter₂.mpr (fun k hk=>?_)⟩
      rcases Finset.mem_insert.mp hk with rfl|ks
      · exact inner (mem_iInter₂.mp keep j js)
      · exact mem_iInter₂.mp keep k ks

namespace CutOrientation
variable {p:I→X} (A:(i:I)→SingletonCut (p i))

def oriented (v:I→Bool) (i:I):SingletonCut (p i):=if v i then A i else (A i).swap

def Consistent (v:I→Bool):Prop:=∀i j,((oriented A v i).left∩(oriented A v j).left).Nonempty

def support (v:I→Bool):Set X:=⋂i,(oriented A v i).left

theorem supported [CompactSpace X] (v:I→Bool) (hv:Consistent A v):(support A v).Nonempty:=
  singleton_sides_helly (oriented A v) hv

def median (a b c:I→Bool) (i:I):Bool:=if a i=b i then a i else c i

private theorem majority_two (a b c:I→Bool) (i j:I):
    (median a b c i=a i ∧ median a b c j=a j) ∨
    (median a b c i=b i ∧ median a b c j=b j) ∨
    (median a b c i=c i ∧ median a b c j=c j):=by
  cases ai:a i <;> cases bi:b i <;> cases ci:c i <;> cases aj:a j <;> cases bj:b j <;> cases cj:c j <;>
    simp [median,ai,bi,ci,aj,bj,cj]

theorem median_consistent {a b c:I→Bool} (ha:Consistent A a) (hb:Consistent A b) (hc:Consistent A c):
    Consistent A (median a b c):=by
  intro i j
  have lift (u:I→Bool) (valid:Consistent A u) (iE:median a b c i=u i) (jE:median a b c j=u j):
      ((oriented A (median a b c) i).left∩(oriented A (median a b c) j).left).Nonempty:=by
    simpa only [oriented,iE,jE] using valid i j
  rcases majority_two a b c i j with h|h|h
  · exact lift a ha h.1 h.2
  · exact lift b hb h.1 h.2
  · exact lift c hc h.1 h.2

theorem different_seam {a b:I→Bool} (i:I) (ne:a i≠b i):support A a∩support A b⊆{p i}:=by
  rintro x ⟨ha,hb⟩
  have l:=mem_iInter.mp ha i;have r:=mem_iInter.mp hb i
  cases e:a i <;> cases f:b i <;> simp_all [oriented,SingletonCut.swap] <;>
    first | exact (show x∈({p i}:Set X) from (A i).seam ▸ (show x∈(A i).left∩(A i).right from ⟨r,l⟩))
          | exact (show x∈({p i}:Set X) from (A i).seam ▸ (show x∈(A i).left∩(A i).right from ⟨l,r⟩))

end CutOrientation
#print axioms singleton_sides_helly
#print axioms CutOrientation.median_consistent
end WellNestedWordProblem.Geometry.RayBoundary

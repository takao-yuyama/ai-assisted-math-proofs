import WNGeometryRationalCutQuotient
import Mathlib.Algebra.Order.Group.OrderIso

/-! Every two distinct points in the rational quotient are separated
by the image of an actual singleton cut. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open Set Topology
variable {X:Type} [TopologicalSpace X] [ConnectedSpace X]

private theorem RationalCuts.point_beyond {x y:X} (a:RationalCuts x y) {i j:ℚ} (lt:i<j):
    a.point j∉(a.side i).left:=by
  intro l
  have r:a.point j∉(a.side i).right:=by
    intro yes
    exact lt.ne (a.injective (show a.point j=a.point i from (show a.point j∈({a.point i}:Set X)
      from (a.side i).seam ▸ (show a.point j∈(a.side i).left∩(a.side i).right from ⟨l,yes⟩)))).symm
  exact (a.nested lt).le r ((show a.point j∈(a.side j).left∩(a.side j).right from (a.side j).seam ▸ mem_singleton _).2)

private theorem RationalCuts.distinct_middle {x y:X} (a:RationalCuts x y):
    rationalProjection x≠rationalProjection (a.point 0):=by
  let e:ℚ↪oℚ:=(OrderIso.addRight (-2:ℚ)).toOrderEmbedding
  let b:=a.restrictTo e x y (fun t=>a.left _) (fun t=>a.right _)
  have lt:e 1<0:=by change (1:ℚ)+(-2)<0;norm_num
  intro same
  exact (Quotient.exact same : (rationalCutSetoid X).r x (a.point 0)).false
    (b.rectangle x (a.point 0) (b.left 0) (a.point_beyond lt)).some

variable [T2Space X] [CompactSpace X]

private theorem fibre_meeting_sides {p:X} (A:SingletonCut p) (z:RationalQuot X)
    (left:z∈rationalProjection '' A.left) (right:z∈rationalProjection '' A.right):
    z=rationalProjection p:=by
  by_contra ne
  obtain ⟨x,rfl⟩:=Quotient.exists_rep z
  let F:=rationalCutClass x
  have inF {u:X} (eq:rationalProjection u=rationalProjection x):u∈F:=Quotient.exact eq.symm
  have miss:p∉F:=fun mem=>ne (Quotient.sound mem)
  have dis:F∩(A.left∩A.right)=∅:=by rw [A.seam];exact Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_singleton_right.mpr miss)
  obtain ⟨l,ll,le⟩:=left;obtain ⟨r,rr,re⟩:=right
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp (rational_class_connected x).2 _ _
      A.leftClosed A.rightClosed (A.cover ▸ subset_univ _) dis with fl|fr
  · exact notMem_empty r (dis ▸ (show r∈F∩(A.left∩A.right) from ⟨inF re,fl (inF re),rr⟩))
  · exact notMem_empty l (dis ▸ (show l∈F∩(A.left∩A.right) from ⟨inF le,ll,fr (inF le)⟩))

theorem rational_separates {x y:RationalQuot X} (ne:x≠y):
    ∃(p:X)(B:SingletonCut (rationalProjection p)),x∈B.rightᶜ ∧ y∈B.leftᶜ:=by
  classical
  obtain ⟨v,rfl⟩:=Quotient.exists_rep x
  obtain ⟨w,rfl⟩:=Quotient.exists_rep y
  obtain ⟨a⟩:Nonempty (RationalCuts v w):=not_isEmpty_iff.mp (fun empty=>ne (Quotient.sound empty))
  let p:=a.point 0;let A:=a.side 0;let π:=@rationalProjection X _ _
  have vp:π v≠π p:=a.distinct_middle
  have wp:π w≠π p:=by simpa [RationalCuts.reverse,p,π] using a.reverse.distinct_middle
  have seam:(π '' A.left)∩(π '' A.right)={π p}:=by
    ext z;constructor
    · rintro ⟨l,r⟩;exact fibre_meeting_sides A z l r
    · rintro rfl
      have pin:p∈A.left∩A.right:=A.seam ▸ mem_singleton _
      exact ⟨mem_image_of_mem _ pin.1,mem_image_of_mem _ pin.2⟩
  have vl:π v∈π '' A.left:=mem_image_of_mem _ ((show v∈A.left∪A.right from A.cover ▸ mem_univ _).resolve_right (a.left 0))
  have wr:π w∈π '' A.right:=mem_image_of_mem _ ((show w∈A.left∪A.right from A.cover ▸ mem_univ _).resolve_left (a.right 0))
  have vr:π v∉π '' A.right:=fun h=>vp (show π v∈({π p}:Set _) from seam ▸ (show π v∈(π '' A.left)∩(π '' A.right) from ⟨vl,h⟩))
  have wl:π w∉π '' A.left:=fun h=>wp (show π w∈({π p}:Set _) from seam ▸ (show π w∈(π '' A.left)∩(π '' A.right) from ⟨h,wr⟩))
  have cov:π '' A.left∪π '' A.right=univ:=by
    rw [←image_union,A.cover,image_univ];exact range_eq_univ.mpr Quotient.mk_surjective
  exact ⟨p,⟨π '' A.left,π '' A.right,rational_projection_closed _ A.leftClosed,rational_projection_closed _ A.rightClosed,cov,seam,⟨π v,vr⟩,⟨π w,wl⟩⟩,vr,wl⟩

#print axioms rational_separates
end WellNestedWordProblem.Geometry.RayBoundary

import WNGeometryFiniteFrameMarking

/-! In the finite-frame marking the metric is the sum of the
original metric and the discrete distance on frames. Hence a
geodesic between two points of a slice stays in that slice. -/
namespace WellNestedWordProblem.Geometry

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open MullerSchupp.GrammarDifferences (read)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G Q T : Type} [GroupLaw G] [Group Q] [Finite Q] {ev : T → G}

omit [Finite Q] in
private theorem proper_frame_move_uses_right_letter (w : List (T⊕Q)) :
    letI := WNPlane.projectLaw (G×Q)
    (read (frameAlphabet ev) w).2≠1 →
      (w.filterMap (Sum.elim (some : T → Option T) (fun _=>none))).length<w.length := by
  let _ := WNPlane.projectLaw (G×Q)
  induction w with
  | nil => exact fun h=>(h rfl).elim
  | cons a w ih =>
    cases a with
    | inl a =>
      intro h
      change 1*(read (frameAlphabet ev) w).2≠1 at h
      rw [one_mul] at h
      have strict := ih h
      exact Nat.succ_lt_succ strict
    | inr a =>
      intro _
      change (List.filterMap (Sum.elim (some : T→Option T) (fun _=>none)) w).length < w.length+1
      exact Nat.lt_succ_of_le (List.length_filterMap_le ..)

theorem finite_frame_metric_on_slice (m : Marking ev) (x y : G) (q : Q) :
    letI := WNPlane.projectLaw (G×Q)
    (wordDistance (finiteFrameMarking (Q:=Q) m)).d (x,q) (y,q)=(wordDistance m).d x y := by
  let _ := WNPlane.projectLaw (G×Q)
  let n := finiteFrameMarking (Q:=Q) m
  apply Nat.le_antisymm _ (finite_frame_projection_metric m (x,q) (y,q)).1
  obtain ⟨w,eq,count⟩ := m.shortest (x⁻¹*y)
  have len := n.read_le (w.map Sum.inl)
  rw [read_frame_left,eq,List.length_map,count] at len
  have dis : ((x,q)⁻¹*(y,q) : G×Q)=(x⁻¹*y,1) := Prod.ext rfl (inv_mul_cancel q)
  change n.norm.len ((x,q)⁻¹*(y,q)) ≤ m.norm.len (x⁻¹*y)
  rwa [dis]

theorem finite_frame_metric_lower_of_different (m : Marking ev) (x y : G×Q) (diff : x.2≠y.2) :
    letI := WNPlane.projectLaw (G×Q)
    (wordDistance m).d x.1 y.1+1 ≤ (wordDistance (finiteFrameMarking (Q:=Q) m)).d x y := by
  let _ := WNPlane.projectLaw (G×Q)
  let n := finiteFrameMarking (Q:=Q) m
  let g := x⁻¹*y
  obtain ⟨w,eq,count⟩ := n.shortest g
  have moves : g.2≠1 := by
    change x.2⁻¹*y.2≠1
    exact fun same=>diff (inv_mul_eq_one.mp same)
  have need : (read (frameAlphabet ev) w).2≠1 := by rwa [eq]
  have strict := proper_frame_move_uses_right_letter (ev:=ev) w need
  have projected := projected_frame_read (ev:=ev) w
  rw [eq] at projected
  have bound := m.read_le (w.filterMap (Sum.elim some (fun (_ : Q)=>none)))
  rw [←projected] at bound
  exact Nat.succ_le_of_lt (bound.trans_lt (strict.trans_eq count))

theorem finite_frame_quasiconvex_slice (m : Marking ev) {A : Set G} {B : ℕ}
    (qc : SetConvex (wordDistance m) A B) (q : Q) :
    letI := WNPlane.projectLaw (G×Q)
    SetConvex (wordDistance (finiteFrameMarking (Q:=Q) m)) {x | x.1∈A ∧ x.2=q} B := by
  let _ := WNPlane.projectLaw (G×Q)
  let N := wordDistance (finiteFrameMarking (Q:=Q) m)
  intro a first last i hi
  have fst (j : ℕ) (hj : j≤a.n) : (a.v j).2=q := by
    by_contra out
    have d1 := finite_frame_metric_lower_of_different m a.first (a.v j)
      (fun same=>out (same.symm.trans first.2))
    have d2 := finite_frame_metric_lower_of_different m (a.v j) a.last
      (fun same=>out (same.trans last.2))
    have triangle := (wordDistance m).triangle a.first.1 (a.v j).1 a.last.1
    have total : N.d a.first a.last=(wordDistance m).d a.first.1 a.last.1 := by
      have eq (x y : G×Q) (hx : x.2=q) (hy : y.2=q) :
          N.d x y=(wordDistance m).d x.1 y.1 := by
        have lx : x=(x.1,q) := Prod.ext rfl hx
        have ly : y=(y.1,q) := Prod.ext rfl hy
        exact (congrArg₂ N.d lx ly).trans (finite_frame_metric_on_slice m x.1 y.1 q)
      exact eq _ _ first.2 last.2
    rw [a.from_first j hj] at d1
    rw [a.to_last j hj] at d2
    rw [a.endpoints] at total
    omega
  have sliceIso (j k : ℕ) (hj : j≤a.n) (hk : k≤a.n) :
      N.d (a.v j) (a.v k)=(wordDistance m).d (a.v j).1 (a.v k).1 := by
    have left : a.v j=((a.v j).1,q) := Prod.ext rfl (fst j hj)
    have right : a.v k=((a.v k).1,q) := Prod.ext rfl (fst k hk)
    calc
      N.d (a.v j) (a.v k) = N.d ((a.v j).1,q) ((a.v k).1,q) := congrArg₂ N.d left right
      _ = _ := finite_frame_metric_on_slice m (a.v j).1 (a.v k).1 q
  let b : Arc (wordDistance m) := ⟨a.n,fun j=>(a.v j).1,fun j k ord hk=>
    (sliceIso j k (ord.trans hk) hk).symm.trans (a.iso j k ord hk)⟩
  obtain ⟨z,hz,dz⟩ := qc b first.1 last.1 i hi
  refine ⟨(z,q),⟨hz,rfl⟩,?_⟩
  have e : a.v i=((a.v i).1,q) := Prod.ext rfl (fst i hi)
  have compare := congrArg (fun x=>N.d x (z,q)) e
  exact compare.trans_le ((finite_frame_metric_on_slice m (a.v i).1 z q).trans_le dz)

end
end WellNestedWordProblem.Geometry

#print axioms WellNestedWordProblem.Geometry.finite_frame_quasiconvex_slice

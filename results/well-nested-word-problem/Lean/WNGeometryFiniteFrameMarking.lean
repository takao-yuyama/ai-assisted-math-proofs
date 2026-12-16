import WellNestedWordProblem.CubicalGeometry.FilledWordMarking
import WNPlaneCyclic

/-! Adjoining a finite group of frames changes word distances
by at most one after projection to the original group. -/
namespace WellNestedWordProblem.Geometry

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open MullerSchupp.GrammarDifferences (read)
open WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup

noncomputable section

variable {G Q T : Type} [GroupLaw G] [Group Q] [Finite Q] {ev : T → G}

def frameAlphabet (ev : T → G) : T⊕Q → G×Q :=
  Sum.elim (fun a=>(ev a,1)) (fun q=>(1,q))

omit [Finite Q] in
theorem read_frame_left (w : List T) :
    letI := WNPlane.projectLaw (G×Q)
    read (frameAlphabet (Q:=Q) ev) (w.map Sum.inl)=(read ev w,1) := by
  let _ := WNPlane.projectLaw (G×Q)
  induction w with
  | nil => rfl
  | cons a w ih =>
    change (ev a,1)*read (frameAlphabet ev) (w.map Sum.inl)=(ev a*read ev w,1)
    rw [ih]
    exact Prod.ext rfl (one_mul _)

omit [Finite Q] in
theorem projected_frame_read (w : List (T⊕Q)) :
    letI := WNPlane.projectLaw (G×Q)
    (read (frameAlphabet ev) w).1=read ev (w.filterMap (Sum.elim some (fun _=>none))) := by
  let _ := WNPlane.projectLaw (G×Q)
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a
    · change ev _*(read (frameAlphabet ev) w).1=ev _*read ev _
      rw [ih]
    · change 1*(read (frameAlphabet ev) w).1=read ev _
      rw [one_mul]
      exact ih

def finiteFrameMarking (m : Marking ev) :
    letI := WNPlane.projectLaw (G×Q)
    Marking (frameAlphabet (Q:=Q) ev) := by
  classical
  let _ := WNPlane.projectLaw (G×Q)
  let _ : Fintype Q := Fintype.ofFinite Q
  let frames := (Finset.univ : Finset Q).toList
  refine ⟨m.letters.map Sum.inl ++ frames.map Sum.inr,?_ ,?_ ,?_⟩
  · rintro (a|q)
    · exact List.mem_append_left _ (List.mem_map_of_mem (m.all a))
    · exact List.mem_append_right _ (List.mem_map_of_mem (by simp [frames]))
  · rintro (a|q)
    · obtain ⟨b,read⟩ := m.symmetric a
      exact ⟨.inl b,Prod.ext read (show (1 : Q)=1⁻¹ from inv_one.symm)⟩
    · exact ⟨.inr q⁻¹,Prod.ext (show (1 : G)=1⁻¹ from inv_one.symm) rfl⟩
  · rintro ⟨g,q⟩
    obtain ⟨w,hw⟩ := m.generates g
    refine ⟨w.map Sum.inl ++ [Sum.inr q],?_⟩
    rw [MullerSchupp.GrammarDifferences.read_append,read_frame_left,hw]
    change (g,1)*((1,q)*1)=(g,q)
    simp

theorem finite_frame_projection_metric (m : Marking ev) (x y : G×Q) :
    letI := WNPlane.projectLaw (G×Q)
    (wordDistance m).d x.1 y.1 ≤ (wordDistance (finiteFrameMarking (Q:=Q) m)).d x y ∧
      (wordDistance (finiteFrameMarking (Q:=Q) m)).d x y≤(wordDistance m).d x.1 y.1+1 := by
  let _ := WNPlane.projectLaw (G×Q)
  let n := finiteFrameMarking (Q:=Q) m
  let g := x⁻¹*y
  change m.norm.len g.1 ≤ n.norm.len g ∧ n.norm.len g ≤ m.norm.len g.1+1
  constructor
  · obtain ⟨w,readW,count⟩ := n.shortest g
    have eq := projected_frame_read (ev:=ev) w
    rw [readW] at eq
    have low := m.read_le (w.filterMap (Sum.elim some (fun (_ : Q)=>none)))
    rw [←eq] at low
    exact low.trans ((List.length_filterMap_le ..).trans_eq count)
  · obtain ⟨w,equal,count⟩ := m.shortest g.1
    let w' : List (T⊕Q) := w.map Sum.inl ++ [.inr g.2]
    have readW : read (frameAlphabet ev) w'=g := by
      unfold w'
      rw [MullerSchupp.GrammarDifferences.read_append,read_frame_left,equal]
      change (g.1,1)*((1,g.2)*1)=g
      simp
    have high := n.read_le w'
    rw [readW] at high
    exact high.trans_eq (by simp [w',count])

theorem finite_frame_hyperbolicity (m : Marking ev) (C : ℕ)
    (hyp : Rips.FourPoint (wordDistance m) C) :
    letI := WNPlane.projectLaw (G×Q)
    Rips.FourPoint (wordDistance (finiteFrameMarking (Q:=Q) m)) (C+2) := by
  let _ := WNPlane.projectLaw (G×Q)
  let N := wordDistance (finiteFrameMarking (Q:=Q) m)
  intro u v w z
  have close := hyp u.1 v.1 w.1 z.1
  have b (x y : G×Q) : (wordDistance m).d x.1 y.1 ≤ N.d x y ∧
      N.d x y≤(wordDistance m).d x.1 y.1+1 := finite_frame_projection_metric m x y
  have left := (b u v).2
  have right := (b w z).2
  have m1 : (wordDistance m).d u.1 w.1+(wordDistance m).d v.1 z.1≤N.d u w+N.d v z :=
    Nat.add_le_add (b u w).1 (b v z).1
  have m2 : (wordDistance m).d u.1 z.1+(wordDistance m).d w.1 v.1≤N.d u z+N.d w v :=
    Nat.add_le_add (b u z).1 (b w v).1
  have maximum := max_le_max m1 m2
  change N.d u v+N.d w z ≤ max (N.d u w+N.d v z) (N.d u z+N.d w v)+(C+2)
  omega

end
end WellNestedWordProblem.Geometry

#print axioms WellNestedWordProblem.Geometry.finite_frame_hyperbolicity

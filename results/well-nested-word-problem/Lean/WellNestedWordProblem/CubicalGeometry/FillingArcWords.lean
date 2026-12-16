import WellNestedWordProblem.CubicalGeometry.FillingProjectedPolygons

/-! Recording every vertex of a marked geodesic in its generator word. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup
variable {A T : Type} [GroupLaw A] {ev:T→A}

theorem arc_word (m : Marking ev) (a : Arc (wordDistance m)) :
    ∃w : List T,w.length=a.n ∧ (w.map ev).prod=a.first⁻¹*a.last ∧
      ∀i≤a.n,a.first*(((w.map ev).take i).prod)=a.v i := by
  have build (k : Nat) (hk : k≤a.n) : ∃w : List T,w.length=k ∧ ∀i≤k,a.first*(((w.map ev).take i).prod)=a.v i := by
    induction k with
    | zero =>
      exact ⟨[],rfl,fun i hi => by obtain rfl : i=0 := Nat.le_zero.mp hi; simp [Arc.first]⟩
    | succ k ih =>
      obtain ⟨w,len,vertex⟩ := ih (by omega)
      obtain ⟨r,eq,rl⟩ := m.shortest ((a.v k)⁻¹*a.v (k+1))
      rw [group_read] at eq
      have unit := a.iso k (k+1) (by omega) hk
      change m.norm.len ((a.v k)⁻¹*a.v (k+1))=_ at unit
      have size : r.length=1 := by omega
      refine ⟨w++r,by simp [len,size],?_⟩
      intro i hi
      by_cases small : i≤k
      · simpa only [List.map_append,List.take_append_of_le_length (by simpa only [List.length_map,len] using small : i≤(w.map ev).length)] using vertex i small
      · obtain rfl : i=k+1 := by omega
        have all : ((w++r).map ev).length=k+1 := by simp [len,size]
        rw [show ((w++r).map ev).take (k+1)=(w++r).map ev from List.take_of_length_le all.le,List.map_append,List.prod_append,←mul_assoc]
        have prev := vertex k le_rfl
        rw [List.take_of_length_le (by rw [List.length_map,len] : (w.map ev).length≤k)] at prev
        rw [prev,eq]
        group
  obtain ⟨w,size,h⟩ := build a.n le_rfl
  refine ⟨w,size,?_,h⟩
  have end_ := h a.n le_rfl
  rw [List.take_of_length_le (by rw [List.length_map,size] : (w.map ev).length≤a.n)] at end_
  exact (inv_mul_eq_iff_eq_mul.mpr end_.symm).symm

#print axioms arc_word
end WellNestedWordProblem.CubicalGeometry.Depth.FillingWords

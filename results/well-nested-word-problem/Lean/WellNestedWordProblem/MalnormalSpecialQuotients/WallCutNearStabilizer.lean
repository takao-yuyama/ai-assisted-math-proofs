import WellNestedWordProblem.MalnormalSpecialQuotients.WallCutSupportOrbits
import WellNestedWordProblem.MalnormalSpecialQuotients.CarrierPullbackCuts

/-! The cut and its stabilizer have a common finite set of
offsets on the marked Cayley graph. -/
namespace WellNestedWordProblem.Geometry.Walls

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G T W : Type} [GroupLaw G] [MulAction G W] {ev : T→G}
variable (m : Marking ev) (side : W→G→Bool)

theorem constant_away_from_wall_stabilizer
    (natural : ∀ (g : G) w x,side (g • w) (g*x)=side w x)
    (finite : ∀ x : G,{u : W | side u 1≠side u x}.Finite) (w : W) :
    ∃ R : ℕ,∀ x y,(wordDistance m).d x y≤1 →
      ¬NearSet (wordDistance m) R x (MulAction.stabilizer G w : Set G) →
      ¬NearSet (wordDistance m) R y (MulAction.stabilizer G w : Set G) →
        side w x=side w y := by
  classical
  let D := wordDistance m
  obtain ⟨I,finiteI,root,_,cover⟩ := finite_cut_support_orbits m side natural w finite
  let _ : Finite I := finiteI
  let _ : Fintype I := Fintype.ofFinite I
  let R := Finset.univ.sup (fun i : I=>D.d (root i) 1)
  refine ⟨R,?_⟩
  intro x y short apart _
  by_contra direction
  have ne : x≠y := fun eq=>direction (congrArg (side w) eq)
  have positive : 0<D.d x y := by
    apply Nat.pos_of_ne_zero
    intro eq
    apply ne
    obtain ⟨w,read,count⟩ := m.shortest (x⁻¹*y)
    change m.norm.len (x⁻¹*y)=0 at eq
    obtain rfl := List.length_eq_zero_iff.mp (count.trans eq)
    exact inv_mul_eq_one.mp read.symm
  change D.d x y≤1 at short
  have unit : D.d x y=1 := by omega
  obtain ⟨i,k,eq⟩ := cover x ⟨y,unit,direction⟩
  apply apart
  refine ⟨k.val,k.property,?_⟩
  have tr : D.d (k.val*root i) (k.val*1)=D.d (root i) 1 := MullerSchupp.CenterGeometry.dist_translate m.norm _ _ _
  rw [mul_one,←eq] at tr
  exact tr.trans_le (Finset.le_sup (f:=fun i : I=>D.d (root i) 1) (Finset.mem_univ i))

end
end WellNestedWordProblem.Geometry.Walls

#print axioms WellNestedWordProblem.Geometry.Walls.constant_away_from_wall_stabilizer

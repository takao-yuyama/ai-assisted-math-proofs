import WellNestedWordProblem.CubicalGeometry.FillingConstraintProducts
import WellNestedWordProblem.CubicalGeometry.FillingIncidentSpellings

/-! Fixed ordinary factors have no mutable letters. For a variable
cell-group factor, absorption preserves both its ambient quotient
value and the prescribed coset of the finite-index subgroup. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup
variable {G T A I J : Type} [GroupLaw G] [Group A] {ev : T→G} {m : Marking ev} {P : I→Subgroup G}
  {N : (i:I)→Subgroup (P i)} {H : J→Subgroup G} {K : (j:J)→Subgroup (H j)}

private theorem clean_read [DecidableEq G] (w : List (Letter P)) : read (w.filter (fun a => decide (a.value≠1)))=read w := by
  classical
  induction w with
  | nil => rfl
  | cons a w ih =>
    by_cases eq : a.value=1 <;> simpa [List.filter,eq] using ih

theorem rigid_factor (m : Marking ev) (P : I→Subgroup G) (N : (i:I)→Subgroup (P i)) (g : G) :
    ∃w : List (Letter P),read w=g ∧ PreparedFactor m N {g} (m.norm.len g) w := by
  classical
  obtain ⟨u,rep,len,small,only_⟩ := ordinary_word m P g
  let w := u.filter (fun a => decide (a.value≠1))
  have val : read w=g := (clean_read u).trans rep
  have info (t : Letter P) (ht : t∈w) : t∈u ∧ t.value≠1 := by simpa [w] using List.mem_filter.mp ht
  refine ⟨w,val,val,⟨w.map (fun a => [a]),by rw [←List.flatMap_def,List.flatMap_singleton'],by simpa [w,←len] using List.length_filter_le (p:=fun a : Letter P => decide (a.value≠1)) u,?_⟩,?_⟩
  · intro a ha
    obtain ⟨t,mem,rfl⟩ := List.mem_map.mp ha
    have st := small t (info t mem).1
    have one := tag_short (letter_step (1:G) t st)
    have ne := (info _ mem).2
    have nonzero : (electricDistance m P).d 1 t.value≠0 := by
      intro z
      exact ne ((electric_connected m P).dist_eq_zero_iff.mp z).symm
    refine ⟨by simpa using st,?_⟩
    change (electricDistance m P).d 1 (read [t])=1
    rw [read_cons,read_nil,mul_one]
    simp only [one_mul] at one
    omega
  · intro l r i h k e _
    have mem : Letter.peripheral i h∈w := e ▸ List.mem_append_right _ List.mem_cons_self
    obtain ⟨z,bad⟩ := only_ _ (info _ mem).1
    contradiction

def specified (π : G→*A) (K : (j:J)→Subgroup (H j)) (j : J) (h : H j) : Set G :=
  {g | ∃x : H j,x.val=g ∧ x*h⁻¹∈K j ∧ π g=π h.val}

theorem specified_start (π : G→*A) (K : (j:J)→Subgroup (H j)) (j : J) (h : H j) :
    h.val∈specified π K j h := ⟨h,rfl,by simp,rfl⟩

theorem variable_factor (π : G→*A) (j : J) (b : H j) (w : List (Letter P))
    (straight : Straight m w) (inside : read w∈specified π K j b) (inc : IncidentWord P (H j) w)
    (kills : ∀i (n : P i),n∈N i → π n.val=1)
    (incident : ∀i x,Infinite (P i⊓(H j).map (MulAut.conj x⁻¹).toMonoidHom : Subgroup G) →
      ∀n : P i,n∈N i → ∃k : H j,k∈K j ∧ k.val=x*n.val*x⁻¹) :
    PreparedFactor m N (specified π K j b) 1 w := by
  refine ⟨inside,⟨[w],by simp,le_rfl,by simpa using straight⟩,?_⟩
  intro l r i h k pat diff
  let n := k*h⁻¹
  obtain ⟨t,tk,teq⟩ := incident i (read l) (inc l r i h pat) n diff
  obtain ⟨a,aeq,ak,ap⟩ := inside
  have eq : read (l++.peripheral i k::r)=t.val*read w := by
    rw [teq,pat]
    simp only [read_append,read_cons,Letter.value,n,Subgroup.coe_mul,Subgroup.coe_inv]
    group
  have fixed : π t.val=1 := by
    rw [teq,map_mul,map_mul,kills i n diff,map_inv]
    simp
  refine ⟨t*a,by rw [Subgroup.coe_mul,aeq,eq],?_,?_⟩
  · simpa only [mul_assoc] using (K j).mul_mem tk ak
  · simp [eq,map_mul,fixed,ap]

#print axioms rigid_factor
#print axioms variable_factor
end WellNestedWordProblem.CubicalGeometry.Depth.FillingWords

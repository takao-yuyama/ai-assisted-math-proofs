import WNPlaneCyclicRows

/-! Selection of a complete set of signed expansion rows from one
shortest identity. Rows are lists of length one less than the relation. -/
namespace WNPlane.ShortCoset
open MullerSchupp.ParentCosets (Related InfiniteOrder)
open WellNestedWordProblem.PowerRays (separated)
attribute [local instance] WNPlane.projectInstance
variable {G : Type} [Group G]

def alphabet (w : List G) := w++w.map (·⁻¹)

theorem alphabet_live (w : List G) (live : ∀g∈w,InfiniteOrder g) : ∀g∈alphabet w,InfiniteOrder g := by
  intro g hg
  rcases List.mem_append.mp hg with h|h
  · exact live _ h
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    exact infinite_inverse (live _ hx)

theorem signed_row (w : List G) (double : separated (w++w))
    (unit : ∀n:ℕ,pure w n=1) (z : G) (hz : z∈alphabet w) :
    ∃l : List G,l.length+1=w.length ∧ (∀g∈l,g∈alphabet w) ∧
      separated (l++[z⁻¹]) ∧ ∀n:ℕ,pure l n=z^n := by
  have one (x : G) (hx : x∈w) : ∃v : List G,v.length+1=w.length ∧
      (∀g∈v,g∈w) ∧ separated (v++[x]) ∧ separated (v.reverse.map (·⁻¹)++[x⁻¹]) ∧
      ∀n:ℕ,pure v n=(x⁻¹)^n ∧ pure (v.reverse.map (·⁻¹)) n=x^n := by
    obtain ⟨p,q,eq⟩ := List.append_of_mem hx
    subst w
    obtain ⟨s,t⟩ := rotation_sep p q x double
    refine ⟨q++p,by simp; omega,?_,s,t,row_powers _ _ _ unit⟩
    intro g hg
    rcases List.mem_append.mp hg with h|h <;> simp [h]
  rcases List.mem_append.mp hz with h|h
  · obtain ⟨l,length,mem,_,sep,expansion⟩ := one z h
    refine ⟨l.reverse.map (·⁻¹),by simpa using length,?_,sep,fun n => (expansion n).2⟩
    intro g hg
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hg
    exact List.mem_append_right _ (List.mem_map.mpr ⟨x,mem x (List.mem_reverse.mp hx),rfl⟩)
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    obtain ⟨l,length,mem,sep,_,expansion⟩ := one x hx
    exact ⟨l,length,fun g h => List.mem_append_left _ (mem g h),by simpa using sep,fun n => (expansion n).1⟩

#print axioms signed_row
end WNPlane.ShortCoset

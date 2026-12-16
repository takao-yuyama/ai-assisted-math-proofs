import WellNestedWordProblem.CubicalGeometry.PhysicalWallMultiplicity
import Mathlib.Data.ZMod.Basic

/-! Grouping finitely separating walls into classes gives parity
walls. Their signs are obtained by counting crossings modulo two
inside each class, including when a class contains many walls. -/
namespace WellNestedWordProblem.Geometry.Walls

open scoped BigOperators Classical
noncomputable section

variable {C W V : Type} (classify : W→C) (side : W→V→Bool)

def classSeparator (c : C) (x y : V) : Set W :=
  {w | classify w=c ∧ side w x≠side w y}

variable (finite : ∀ x y,(physicalSeparators side x y).Finite)

include finite in
theorem class_separator_finite (c : C) (x y : V) : (classSeparator classify side c x y).Finite :=
  (finite x y).subset (fun _ h => h.2)

def classParity (c : C) (x y : V) : ZMod 2 := (classSeparator classify side c x y).ncard

theorem class_parity_refl (c : C) (x : V) : classParity classify side c x x=0 := by
  have e : classSeparator classify side c x x=∅ := by ext w; simp [classSeparator]
  simp [classParity,e]

include finite in
private theorem class_parity_in_pool (c : C) (x y : V)
    (pool : Finset W) (contains : classSeparator classify side c x y⊆(pool : Set W)) :
    classParity classify side c x y=
      ∑ w∈pool,if w∈classSeparator classify side c x y then (1 : ZMod 2) else 0 := by
  classical
  let separated := class_separator_finite classify side finite c x y
  have same : pool.filter (·∈classSeparator classify side c x y)=separated.toFinset := by
    ext w
    rw [Finset.mem_filter,separated.mem_toFinset]
    exact ⟨And.right,fun yes => ⟨contains yes,yes⟩⟩
  rw [←Finset.sum_filter,same,Finset.sum_const,nsmul_eq_mul,mul_one]
  simp only [classParity,Set.ncard_eq_toFinset_card _ separated]

include finite in
theorem class_parity_triangle (c : C) (x y z : V) :
    classParity classify side c x z=classParity classify side c x y+classParity classify side c y z := by
  classical
  let pool := (finite x y).toFinset∪(finite y z).toFinset
  have xy : classSeparator classify side c x y⊆(pool : Set W) :=
    fun w h => Finset.mem_union_left _ ((finite x y).mem_toFinset.mpr h.2)
  have yz : classSeparator classify side c y z⊆(pool : Set W) :=
    fun w h => Finset.mem_union_right _ ((finite y z).mem_toFinset.mpr h.2)
  have xz : classSeparator classify side c x z⊆(pool : Set W) := by
    intro w mem
    by_cases h : side w x=side w y
    · exact yz ⟨mem.1,fun e => mem.2 (h.trans e)⟩
    · exact xy ⟨mem.1,h⟩
  rw [class_parity_in_pool classify side finite c x z pool xz,class_parity_in_pool classify side finite c x y pool xy,
    class_parity_in_pool classify side finite c y z pool yz,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  by_cases yes : classify w=c
  · cases hx : side w x <;> cases hy : side w y <;> cases hz : side w z <;>
      simp [classSeparator,yes,hx,hy,hz,show (1 : ZMod 2)+1=0 by rfl]
  · simp [classSeparator,yes]

theorem class_parity_of_unique_local_flip (c : C) (x y : V) {w : W}
    (changes : physicalSeparators side x y={w}) :
    classParity classify side c x y=if classify w=c then (1 : ZMod 2) else 0 := by
  classical
  have eq : classSeparator classify side c x y={v∈({w} : Set W) | classify v=c} := by
    ext v
    have step : side v x≠side v y ↔ v∈({w} : Set W) := by
      change v∈physicalSeparators side x y ↔ _
      rw [changes]
    exact and_comm.trans (and_congr_left' step)
  by_cases h : classify w=c
  · have one : classSeparator classify side c x y={w} := by
      rw [eq]
      ext v
      simp only [Set.mem_ofPred_eq,Set.mem_singleton_iff]
      exact ⟨And.left,fun e => ⟨e,e ▸ h⟩⟩
    simp [classParity,one,h]
  · have none : classSeparator classify side c x y=∅ := by
      rw [eq]
      ext v
      simp only [Set.mem_ofPred_eq,Set.mem_singleton_iff,Set.mem_empty_iff_false,iff_false]
      rintro ⟨equal,belongs⟩
      exact h (equal ▸ belongs)
    simp [classParity,none,h]

end
end WellNestedWordProblem.Geometry.Walls

#print axioms WellNestedWordProblem.Geometry.Walls.class_parity_triangle
#print axioms WellNestedWordProblem.Geometry.Walls.class_parity_of_unique_local_flip

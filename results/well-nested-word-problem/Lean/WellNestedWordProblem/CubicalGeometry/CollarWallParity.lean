import WellNestedWordProblem.CubicalGeometry.CoarsenedWallParity

/-! A single turn's boundary changes the joined wall parity exactly
when the turn membership changes. The resulting corrected sign is
constant across the collar and therefore extends to its outer side. -/
namespace WellNestedWordProblem.Geometry.Walls

open Relation
open scoped Classical
noncomputable section

variable {C W V : Type} (classify : W→C) (side : W→V→Bool)

theorem class_parity_comm (c : C) (x y : V) :
    classParity classify side c x y=classParity classify side c y x := by
  have same : classSeparator classify side c x y=classSeparator classify side c y x := by
    ext w
    exact and_congr_right' ne_comm
  rw [classParity,classParity,same]

def chamberFlag (U : Set V) (x : V) : ZMod 2 := by
  classical
  exact if x∈U then 1 else 0

theorem class_parity_of_chamber_edges
    (finite : ∀ x y,(physicalSeparators side x y).Finite)
    (c : C) (U : Set V) (step : V→V→Prop)
    (flip : ∀ {x y},step x y →
      classParity classify side c x y=if x∈U ↔ y∈U then (0 : ZMod 2) else 1)
    {x y : V} (path : ReflTransGen step x y) :
    classParity classify side c x y=chamberFlag U x-chamberFlag U y := by
  classical
  induction path with
  | refl => rw [class_parity_refl,sub_self]
  | @tail a b path_ edge ih =>
    rw [class_parity_triangle classify side finite c x a b,ih,flip edge]
    have localEq : (if a∈U ↔ b∈U then (0 : ZMod 2) else 1)=
        chamberFlag U a-chamberFlag U b := by
      by_cases ha : a∈U <;> by_cases hb : b∈U <;>
        simp [chamberFlag,ha,hb,show (0 : ZMod 2)-1=1 by decide]
    rw [localEq,sub_add_sub_cancel]

theorem class_parity_is_chamber_difference
    (finite : ∀ x y,(physicalSeparators side x y).Finite)
    (c : C) (U : Set V) (step : V→V→Prop)
    (flip : ∀ {x y},step x y → ∃ w,physicalSeparators side x y={w} ∧
      (classify w=c ↔ ¬ (x∈U ↔ y∈U))) {x y : V} (path : ReflTransGen step x y) :
    classParity classify side c x y=chamberFlag U x-chamberFlag U y := by
  apply class_parity_of_chamber_edges classify side finite c U step _ path
  intro x y edge
  obtain ⟨w,one,belongs⟩ := flip edge
  rw [class_parity_of_unique_local_flip classify side c x y one]
  by_cases same : x∈U ↔ y∈U <;> simp [belongs,same]

theorem corrected_chamber_side_constant
    (finite : ∀ x y,(physicalSeparators side x y).Finite)
    (c : C) (U : Set V) (step : V→V→Prop)
    (flip : ∀ {x y},step x y → ∃ w,physicalSeparators side x y={w} ∧
      (classify w=c ↔ ¬ (x∈U ↔ y∈U))) (o : V) {x y : V} (path : ReflTransGen step x y) :
    classParity classify side c o x+chamberFlag U x=
      classParity classify side c o y+chamberFlag U y := by
  rw [class_parity_triangle classify side finite c o x y,
    class_parity_is_chamber_difference classify side finite c U step flip path,
    add_assoc,sub_add_cancel]

theorem class_parity_at_two_distinct_banks
    (c : C) {u v : W} {x y : V} (different : classify u≠classify v)
    (crosses : physicalSeparators side x y={u,v}) :
    classParity classify side c x y=
      if classify u=c ∨ classify v=c then (1 : ZMod 2) else 0 := by
  classical
  have read (w : W) : side w x≠side w y ↔ w=u ∨ w=v := by
    change w∈physicalSeparators side x y ↔ _
    rw [crosses]
    simp
  by_cases first : classify u=c
  · have other : classify v≠c := fun same=>different (first.trans same.symm)
    have only : classSeparator classify side c x y={u} := by
      ext w
      simp only [classSeparator,Set.mem_ofPred_eq,read,Set.mem_singleton_iff]
      exact ⟨fun ⟨h,e⟩=>e.elim id (fun eq=>(other (eq ▸ h)).elim),
        fun eq=>⟨eq.symm ▸ first,.inl eq⟩⟩
    simp [classParity,only,first]
  · by_cases last : classify v=c
    · have only : classSeparator classify side c x y={v} := by
        ext w
        simp only [classSeparator,Set.mem_ofPred_eq,read,Set.mem_singleton_iff]
        exact ⟨fun ⟨h,e⟩=>e.elim (fun eq=>(first (eq ▸ h)).elim) id,
          fun eq=>⟨eq.symm ▸ last,.inr eq⟩⟩
      simp [classParity,only,last]
    · have neither : classSeparator classify side c x y=∅ := by
        ext w
        simp only [classSeparator,Set.mem_ofPred_eq,read,Set.mem_empty_iff_false,iff_false]
        exact fun ⟨h,e⟩=>e.elim (fun eq=>first (eq ▸ h)) (fun eq=>last (eq ▸ h))
      simp [classParity,neither,first,last]

theorem class_parity_is_single_bank
    (c : C) {w : W} (h : classify w=c) {x y : V}
    (only : ∀ v,classify v=c → side v x≠side v y → v=w) :
    classParity classify side c x y=(if side w x≠side w y then (1 : ZMod 2) else 0) := by
  classical
  by_cases separates : side w x≠side w y
  · have equal : classSeparator classify side c x y={w} := by
      ext v
      exact ⟨fun h=>only v h.1 h.2,fun eq=>by
        obtain rfl : v=w := eq
        exact ⟨h,separates⟩⟩
    simp [classParity,equal,separates]
  · have empty : classSeparator classify side c x y=∅ := by
      ext v
      simp only [Set.mem_empty_iff_false,iff_false]
      intro hv
      obtain rfl := only v hv.1 hv.2
      exact separates hv.2
    simp [classParity,empty,separates]

end
end WellNestedWordProblem.Geometry.Walls

#print axioms WellNestedWordProblem.Geometry.Walls.corrected_chamber_side_constant
#print axioms WellNestedWordProblem.Geometry.Walls.class_parity_is_single_bank

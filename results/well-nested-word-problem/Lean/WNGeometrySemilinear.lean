import Std

/-! A finite union of translates of finitely generated submonoids of
natural exponent vectors, represented without an external Presburger oracle. -/
namespace WellNestedWordProblem.Geometry.Semilinear

abbrev Vector (I : Type) := I → Nat

def total (w : List (Vector I)) (i : I) := (w.map (fun x => x i)).sum

def linear (base : Vector I) (periods : List (Vector I)) (v : Vector I) : Prop :=
  ∃ terms : List (Vector I), (∀ x ∈ terms, x∈periods) ∧ ∀ i, v i=base i + total terms i

def Set (P : Vector I → Prop) : Prop :=
  ∃ charts : List (Vector I × List (Vector I)), ∀ v, P v ↔ ∃ c∈charts, linear c.1 c.2 v

def ray (b e : Vector I) (t : Nat) : Vector I := fun i => b i + e i*t

theorem period_ray {b e : Vector I} {l : List (Vector I)} (he : e∈l) (t : Nat) :
    linear b l (ray b e t) := by
  refine ⟨List.replicate t e,?_,?_⟩
  · intro u hu
    exact (List.eq_of_mem_replicate hu).symm ▸ he
  · intro i
    simp [ray,total,Nat.mul_comm]

private theorem sum_member {n : Nat} {ns : List Nat} (h : n∈ns) : n≤ns.sum := by
  induction ns with
  | nil => cases h
  | cons j js ih =>
    rcases List.mem_cons.mp h with eq | hj
    · simp [eq]
    · have s := ih hj
      simp only [List.sum_cons]; omega

/-- If the first coordinate is unbounded, a single generator with a
positive first coordinate gives an entire ray of solutions. -/
theorem bounded_coordinate {P : Vector I → Prop} (s : Set P) (i : I)
    (noRay : ∀ b e, 0<e i → (∀ t, P (ray b e t)) → False) : ∃ K, ∀ v, P v → v i ≤ K := by
  obtain ⟨charts,hs⟩ := s
  refine ⟨(charts.map (fun p => p.1 i)).sum,?_⟩
  intro v hv
  obtain ⟨c,hc,terms,inside,values⟩ := (hs v).mp hv
  have zeros : ∀ u∈terms, u i=0 := by
    intro u hu
    apply Nat.eq_zero_of_not_pos
    intro pos
    exact noRay c.1 u pos (fun t => (hs _).mpr ⟨c,hc,period_ray (inside _ hu) t⟩)
  have tot (xs : List (Vector I)) (h : ∀ u∈xs, u i=0) : total xs i=0 := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have first := h x (by simp)
      have tail := ih (fun u hu => h u (by simp [hu]))
      simpa [total,first] using tail
  rw [values,tot terms zeros,Nat.add_zero]
  exact sum_member (List.mem_map.mpr ⟨c,hc,rfl⟩)

#print axioms bounded_coordinate
end WellNestedWordProblem.Geometry.Semilinear

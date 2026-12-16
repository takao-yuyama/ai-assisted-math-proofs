import WNGraphFiniteCuts

/-! The integer coboundary of a cut's characteristic function records
signed edge crossings. On a triangle a crossed edge has precisely one
partner with opposite sign. These are the graph and triangle data for the
initial level-set construction used in the annulus proof. -/

namespace WellNestedWordProblem.GraphEnds

open SimpleGraph

variable {V : Type} {D : SimpleGraph V}

noncomputable def cutValue (S : Set V) (v : V) : ℤ :=
  open Classical in if v ∈ S then 1 else 0

/-- The signed crossing along an edge directed from `u` to `v`. -/
noncomputable def crossingNumber (S : Set V) (u v : V) : ℤ :=
  cutValue S v - cutValue S u

theorem crossingNumber_eq_zero_iff (S : Set V) (u v : V) :
    crossingNumber S u v = 0 ↔ (u ∈ S ↔ v ∈ S) := by
  classical
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [crossingNumber,cutValue,hu,hv]

theorem crossingNumber_symm (S : Set V) (u v : V) :
    crossingNumber S v u = -crossingNumber S u v := by
  simp [crossingNumber]

/-- A triangle has either no crossings or two crossings with opposite signs
in its cyclic boundary orientation. -/
theorem crossingNumbers_on_triangle (S : Set V) (u v w : V) :
    (crossingNumber S u v, crossingNumber S v w, crossingNumber S w u) ∈
      ({(0,0,0),(1,-1,0),(1,0,-1),(-1,1,0),(-1,0,1),(0,1,-1),(0,-1,1)} :
        Set (ℤ × ℤ × ℤ)) := by
  classical
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> by_cases hw : w ∈ S <;>
    simp [crossingNumber,cutValue,hu,hv,hw,Set.mem_insert_iff]

/-- The signed crossing count telescopes to the endpoint values. -/
theorem sum_crossingNumbers (S : Set V) {u v : V} (p : D.Walk u v) :
    (p.darts.map (fun d => crossingNumber S d.fst d.snd)).sum = crossingNumber S u v := by
  induction p with
  | nil => simp [crossingNumber]
  | @cons u v w adj rest ih =>
    rw [Walk.darts_cons,List.map_cons,List.sum_cons,ih]
    change crossingNumber S u v + crossingNumber S v w = crossingNumber S u w
    simp only [crossingNumber]
    omega

theorem sum_crossingNumbers_loop (S : Set V) {u : V} (p : D.Walk u u) :
    (p.darts.map (fun d => crossingNumber S d.fst d.snd)).sum = 0 := by
  rw [sum_crossingNumbers,crossingNumber_eq_zero_iff]

theorem FiniteCut.finite_nonzero_crossingNumbers {S : Set V} (cut : FiniteCut D S) :
    {d : D.Dart | crossingNumber S d.fst d.snd ≠ 0}.Finite := by
  apply ((cut.finiteFrontier.prod cut.finiteFrontier).preimage Dart.toProd_injective.injOn).subset
  intro d ne
  have different : ¬ (d.fst ∈ S ↔ d.snd ∈ S) :=
    fun same => ne ((crossingNumber_eq_zero_iff _ _ _).mpr same)
  exact ⟨FiniteCut.crossing_mem d.adj different,
    FiniteCut.crossing_mem d.adj.symm (fun same => different same.symm)⟩

/-- For every finite set, the cut has an entering walk with both endpoints
outside that set and signed crossing count one. -/
theorem FiniteCut.exists_crossing_walk {S : Set V} (cut : FiniteCut D S)
    (connected : D.Preconnected) (B : Finset V) :
    ∃ u ∉ B, ∃ v ∉ B, ∃ p : D.Walk u v, (p.darts.map (fun d => crossingNumber S d.fst d.snd)).sum = 1 := by
  obtain ⟨u,hu,huB⟩ := (cut.rightInfinite.sdiff B.finite_toSet).nonempty
  obtain ⟨v,hv,hvB⟩ := (cut.leftInfinite.sdiff B.finite_toSet).nonempty
  obtain ⟨p⟩ := connected u v
  refine ⟨u,huB,v,hvB,p,?_⟩
  rw [sum_crossingNumbers]
  have outside : u ∉ S := hu
  exact show cutValue S v - cutValue S u = 1 from by simp [cutValue,hv,outside]

end WellNestedWordProblem.GraphEnds

#print axioms WellNestedWordProblem.GraphEnds.FiniteCut.finite_nonzero_crossingNumbers
#print axioms WellNestedWordProblem.GraphEnds.FiniteCut.exists_crossing_walk
#print axioms WellNestedWordProblem.GraphEnds.crossingNumbers_on_triangle

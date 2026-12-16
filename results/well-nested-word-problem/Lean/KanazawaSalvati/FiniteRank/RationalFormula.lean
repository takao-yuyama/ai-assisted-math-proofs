import KanazawaSalvati.FiniteRank.RationalDecision

/-! A finite comparison system has a rational solution whenever it has a real one.
Only variables occurring in the input need coordinates in Fourier–Motzkin elimination. -/
namespace WellNestedWordProblem.MCFG.FiniteRank.RationalExpr

private def vars : RationalExpr ι → List ι
  | .var i => [i]
  | .const _ => []
  | .scale _ a => vars a
  | .add a b | .min a b | .max a b => vars a ++ vars b

private theorem eval_agree (x y : ι → ℝ) (e : RationalExpr ι) (same : ∀ i ∈ vars e, x i = y i) :
    eval x e = eval y e := by
  induction e with
  | var i => exact same i (by simp [vars])
  | const => rfl
  | scale q e ih => simp only [eval,ih same]
  | add a b ha hb | min a b ha hb | max a b ha hb =>
    have hl := ha (fun i hi => same i (List.mem_append_left _ hi))
    have hr := hb (fun i hi => same i (List.mem_append_right _ hi))
    simp only [eval,hl,hr]

/-- Real and rational feasibility agree for every finite system of comparisons,
even when the ambient variable type itself is infinite. -/
theorem real_feasible_iff_rational (cs : List (RationalExpr ι × RationalExpr ι)) :
    (∃ x : ι → ℝ, Satisfied cs x) ↔ (∃ y : ι → ℚ, Satisfied cs y) := by
  classical
  constructor
  · rintro ⟨x,h⟩
    let S := (cs.flatMap fun p => vars p.1 ++ vars p.2).toFinset
    let E := Fintype.equivFin (Option ↑S)
    let idx (i : ι) := E (if hi : i ∈ S then some ⟨i,hi⟩ else none)
    let lift (j) := (E.symm j).elim 0 (fun i => x i)
    let packed := cs.map (fun p => (rename idx p.1,rename idx p.2))
    have real : Satisfied packed lift := by
      intro _ hm
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
      have on (i) (hi : i ∈ vars p.1 ++ vars p.2) : (lift ∘ idx) i = x i := by
        have mem : i ∈ S := List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨p,hp,hi⟩)
        simp [lift,idx,mem]
      rw [eval_rename,eval_rename,
        eval_agree _ x _ (fun i hi => on i (List.mem_append_left _ hi)),
        eval_agree _ x _ (fun i hi => on i (List.mem_append_right _ hi))]
      exact h p hp
    obtain ⟨y,hy⟩ := (feasible_iff packed).mp ((feasible_iff_real packed).mpr ⟨lift,real⟩)
    exact ⟨y ∘ idx,fun p hp => by simpa only [eval_rename] using hy _ (List.mem_map_of_mem hp)⟩
  · rintro ⟨y,h⟩
    exact ⟨fun i => (y i:ℝ),fun p hp => by simpa only [eval_cast,Rat.cast_le] using h p hp⟩

end WellNestedWordProblem.MCFG.FiniteRank.RationalExpr

import KanazawaSalvati.TupleClosure
import KanazawaSalvati.Layouts

/-! Padding and composition of weak regroupings. -/

namespace WellNestedWordProblem.MCFG

namespace Regroup

theorem split_output {α : Type*} {input front tail : WellNestedMCFG.Tuple α}
    (h : Regroup input (front ++ tail)) :
    ∃ a b, input = a ++ b ∧ Regroup a front ∧ Regroup b tail := by
  induction front generalizing input with
  | nil => exact ⟨[], input, by simp, .nil, h⟩
  | cons w front ih =>
    cases h with
    | cons block h =>
      obtain ⟨a, b, he, ha, hb⟩ := ih h
      refine ⟨block ++ a, b, ?_, ?_, hb⟩
      · simp [he, List.append_assoc]
      · exact .cons block ha

theorem trans {α : Type*} {input middle output : WellNestedMCFG.Tuple α}
    (h₁ : Regroup input middle) (h₂ : Regroup middle output) : Regroup input output := by
  induction h₂ generalizing input with
  | nil => cases h₁; exact .nil
  | cons front h₂ ih =>
    obtain ⟨a, b, rfl, ha, hb⟩ := h₁.split_output
    rw [ha.flatten_eq]
    exact .cons a (ih hb)

theorem prepend_input {α : Type*} (u : WellNestedMCFG.Word α) {input output : WellNestedMCFG.Tuple α}
    (h : Regroup input output) (hne : output ≠ []) :
    Regroup (u :: input) (prependWord u output) := by
  cases h with
  | nil => exact False.elim (hne rfl)
  | cons front h =>
    simpa [prependWord] using (Regroup.cons (u :: front) h)

theorem singleton_flatten {α : Type*} (ws : WellNestedMCFG.Tuple α) :
    Regroup (ws.flatten.map (fun a => [a])) ws := by
  induction ws with
  | nil => exact .nil
  | cons w ws ih =>
    simpa [List.map_append, ← List.flatMap_def, ← List.map_eq_flatMap] using
      (Regroup.cons (w.map (fun a => [a])) ih)

end Regroup

def pad {α : Type*} (r : ℕ) (ws : WellNestedMCFG.Tuple α) : WellNestedMCFG.Tuple α :=
  ws ++ List.replicate (r - ws.length) []

theorem pad_length {α : Type*} {r : ℕ} {ws : WellNestedMCFG.Tuple α} (h : ws.length ≤ r) :
    (pad r ws).length = r := by simp [pad]; omega

@[simp] theorem pad_flatten {α : Type*} (r : ℕ) (ws : WellNestedMCFG.Tuple α) :
    (pad r ws).flatten = ws.flatten := by simp [pad]

theorem regroup_pad {α : Type*} (r : ℕ) (ws : WellNestedMCFG.Tuple α) : Regroup ws (pad r ws) := by
  simpa only [List.append_nil, pad] using
    (Regroup.refl ws).append (Regroup.empty (r - ws.length))

theorem regroup_of_pad {α : Type*} (r : ℕ) (ws : WellNestedMCFG.Tuple α) (hne : ws ≠ []) :
    Regroup (pad r ws) ws := (Regroup.refl ws).append_empty_input hne _

theorem UniversalTuples.regroup_pad {α : Type*} {M : WellNestedMCFG.Language α} {r : ℕ}
    {ws out : WellNestedMCFG.Tuple α} (h : UniversalTuples M r (pad r ws))
    (hne : out ≠ []) (ho : out.length ≤ r) (hreg : Regroup ws out) :
    UniversalTuples M r (pad r out) := by
  exact .regroup h ((hreg.append_empty_input hne _).trans (WellNestedWordProblem.MCFG.regroup_pad r out)) (pad_length ho)

theorem UniversalTuples.insert_pad {α : Type*} {M : WellNestedMCFG.Language α} {r : ℕ}
    {u v : WellNestedMCFG.Tuple α} (hu : UniversalTuples M r (pad r u))
    (hv : UniversalTuples M r (pad r v)) (hvne : v ≠ [])
    (hlen : u.length + v.length ≤ r) (i : ℕ) (hi : i ≤ u.length) :
    UniversalTuples M r (pad r (insertTuple u v i)) := by
  have hinput : insertTuple (pad r u) (pad r v) i =
      u.take i ++ (v ++ List.replicate (r - v.length) []) ++ u.drop i ++
        List.replicate (r - u.length) [] := by
    simp [insertTuple, pad, List.take_append, List.drop_append,
      Nat.sub_eq_zero_of_le hi, List.append_assoc]
  have hb : Regroup
      (u.take i ++ (v ++ List.replicate (r - v.length) []) ++ u.drop i)
      (insertTuple u v i) := by
    exact ((Regroup.refl _).append ((Regroup.refl v).append_empty_input hvne _)).append
      (Regroup.refl _)
  have hn : insertTuple u v i ≠ [] := by
    intro he
    have hl := congrArg List.length he
    simp only [insertTuple, List.length_append, List.length_take, List.length_drop,
      List.length_nil, Nat.min_eq_left hi] at hl
    have hvpos := List.length_pos_iff.mpr hvne
    omega
  have hout : (insertTuple u v i).length ≤ r := by
    simp [insertTuple, List.length_take, List.length_drop]
    omega
  refine .binary i hu hv (by omega) ?_ (pad_length hout)
  rw [hinput]
  exact (hb.append_empty_input hn _).trans (WellNestedWordProblem.MCFG.regroup_pad r _)

end WellNestedWordProblem.MCFG

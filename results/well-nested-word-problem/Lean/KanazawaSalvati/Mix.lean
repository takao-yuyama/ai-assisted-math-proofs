import KanazawaSalvati.Higman
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Tactic.FinCases
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.NormNum

/-! The alphabet {a,b,c}, MIX, and its minimal nonempty neutral words. -/

namespace WellNestedWordProblem.MCFG

abbrev Letter := Fin 3

def mixWeight (a : Letter) : ℤ × ℤ :=
  if a = 0 then (1, 0) else if a = 1 then (0, 1) else (-1, -1)

def MIX : WellNestedMCFG.Language Letter :=
  {w | w.count 0 = w.count 1 ∧ w.count 1 = w.count 2}

theorem mix_value (w : WellNestedMCFG.Word Letter) :
    value mixWeight w =
      ((w.count 0 : ℤ) - w.count 2, (w.count 1 : ℤ) - w.count 2) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    fin_cases a <;> simp [mixWeight, ih, Prod.add_def] <;> omega

theorem mix_kernel : kernel mixWeight = MIX := by
  ext w
  change value mixWeight w = ((0 : ℤ), (0 : ℤ)) ↔ _
  rw [mix_value, Prod.mk.injEq]
  change _ ↔ w.count 0 = w.count 1 ∧ w.count 1 = w.count 2
  omega

theorem perm_abc_mem_mix {w : WellNestedMCFG.Word Letter} (h : w.Perm [0, 1, 2]) : w ∈ MIX := by
  have h0 := h.count_eq 0
  have h1 := h.count_eq 1
  have h2 := h.count_eq 2
  simp [MIX, h0, h1, h2]

theorem mix_nonempty_counts_pos {w : WellNestedMCFG.Word Letter} (hw : w ∈ MIX) (hne : w ≠ []) :
    ∀ a : Letter, 0 < w.count a := by
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hne
  have hp := List.count_pos_iff.mpr ha
  fin_cases a <;> intro b <;> fin_cases b <;> simp_all [MIX]

theorem mix_contains_abc {w : WellNestedMCFG.Word Letter} (hw : w ∈ MIX) (hne : w ≠ []) :
    ∃ v : WellNestedMCFG.Word Letter, v.Perm [0, 1, 2] ∧ v.Sublist w := by
  apply List.subperm_iff_count.mpr
  intro a
  have hp := mix_nonempty_counts_pos hw hne a
  fin_cases a <;> simpa using hp

theorem minimalNeutral_mix :
    minimalNeutral mixWeight = {w | w.Perm [0, 1, 2]} := by
  ext w
  constructor
  · intro hw
    have hmix : w ∈ MIX := by
      rw [← mix_kernel]
      exact hw.1.2
    obtain ⟨v, hv, hvw⟩ := mix_contains_abc hmix hw.1.1
    have hvne : v ≠ [] := by
      intro h
      have := hv.length_eq
      simp [h] at this
    have hvzero : value mixWeight v = 0 := by
      have hvm := perm_abc_mem_mix hv
      rw [← mix_kernel] at hvm
      exact hvm
    have heq := hw.2 v ⟨hvne, hvzero⟩ hvw
    exact heq ▸ hv
  · intro hw
    have hwne : w ≠ [] := by
      intro h
      have := hw.length_eq
      simp [h] at this
    have hwzero : value mixWeight w = 0 := by
      have hwm := perm_abc_mem_mix hw
      rw [← mix_kernel] at hwm
      exact hwm
    refine ⟨⟨hwne, hwzero⟩, ?_⟩
    intro v hv hvw
    have hvm : v ∈ MIX := by
      rw [← mix_kernel]
      exact hv.2
    have hpos := mix_nonempty_counts_pos hvm hv.1
    have hcount : ∀ a : Letter, v.count a = w.count a := by
      intro a
      have hle := hvw.count_le a
      have h1 := hw.count_eq a
      have hp := hpos a
      have hcountabc : [0, 1, 2].count a = 1 := by fin_cases a <;> decide
      rw [hcountabc] at h1
      omega
    have hperm : v.Perm w := List.perm_iff_count.mpr hcount
    exact hvw.eq_of_length hperm.length_eq

end WellNestedWordProblem.MCFG

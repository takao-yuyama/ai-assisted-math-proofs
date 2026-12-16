import KanazawaSalvati.Words
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Set.Finite.Lattice
import Lean.Elab.Tactic.Omega

/-!
`Regroup input output` partitions the list of input components into consecutive
blocks and concatenates each block.  Blocks may be empty, so these are precisely
the weak cuts of Definition `def:regroup`; components themselves are never cut.
-/

namespace WellNestedWordProblem.MCFG

inductive Regroup {α : Type*} : WellNestedMCFG.Tuple α → WellNestedMCFG.Tuple α → Prop
  | nil : Regroup [] []
  | cons (front : WellNestedMCFG.Tuple α) {tail result : WellNestedMCFG.Tuple α} (h : Regroup tail result) :
      Regroup (front ++ tail) (front.flatten :: result)

namespace Regroup

theorem flatten_map_flatMap {α β : Type*} (f : α → List β) (ws : WellNestedMCFG.Tuple α) :
    (ws.map (List.flatMap f)).flatten = ws.flatten.flatMap f := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [ih, List.flatMap_append]

theorem flatten_eq {α : Type*} {input output : WellNestedMCFG.Tuple α}
    (h : Regroup input output) : output.flatten = input.flatten := by
  induction h with
  | nil => rfl
  | cons front h ih => simp [ih]

theorem refl {α : Type*} (input : WellNestedMCFG.Tuple α) : Regroup input input := by
  induction input with
  | nil => exact .nil
  | cons w ws ih => simpa using (Regroup.cons [w] ih)

theorem empty {α : Type*} (r : ℕ) :
    Regroup ([] : WellNestedMCFG.Tuple α) (List.replicate r []) := by
  induction r with
  | zero => exact .nil
  | succ r ih => exact .cons [] ih

theorem one {α : Type*} (input : WellNestedMCFG.Tuple α) : Regroup input [input.flatten] := by
  simpa using (Regroup.cons input Regroup.nil)

theorem append {α : Type*} {u v u' v' : WellNestedMCFG.Tuple α}
    (hu : Regroup u u') (hv : Regroup v v') :
    Regroup (u ++ v) (u' ++ v') := by
  induction hu with
  | nil => simpa using hv
  | cons front hu ih => simpa [List.append_assoc] using (Regroup.cons front ih)

theorem map_flatMap {α β : Type*} (f : α → List β) {input output : WellNestedMCFG.Tuple α}
    (h : Regroup input output) :
    Regroup (input.map (List.flatMap f)) (output.map (List.flatMap f)) := by
  induction h with
  | nil => exact .nil
  | cons front h ih =>
    simpa only [List.map_append, List.map_cons, flatten_map_flatMap] using
      (Regroup.cons (front.map (List.flatMap f)) ih)

/-- Lift a regrouping of substituted components back to a syntactic template. -/
theorem lift {α β : Type*} (f : α → List β) {input : WellNestedMCFG.Tuple α} {output : WellNestedMCFG.Tuple β}
    (h : Regroup (input.map (List.flatMap f)) output) :
    ∃ ts, Regroup input ts ∧ ts.map (List.flatMap f) = output := by
  generalize he : input.map (List.flatMap f) = mapped at h
  induction h generalizing input with
  | nil =>
    have hi : input = [] := List.map_eq_nil_iff.mp he
    subst input
    exact ⟨[], .nil, rfl⟩
  | @cons front tail result h ih =>
    obtain ⟨a, b, hab, ha, hb⟩ := List.map_eq_append_iff.mp he
    obtain ⟨ts, hts, hmap⟩ := ih hb
    have hflat : a.flatten.flatMap f = front.flatten := by
      rw [← ha]
      exact (flatten_map_flatMap f a).symm
    refine ⟨a.flatten :: ts, hab ▸ Regroup.cons a hts, ?_⟩
    simp only [List.map_cons, hflat, hmap]

theorem finite {α : Type*} (input : WellNestedMCFG.Tuple α) (r : ℕ) :
    {out : WellNestedMCFG.Tuple α | out.length = r ∧ Regroup input out}.Finite := by
  induction r generalizing input with
  | zero =>
    apply (Set.finite_singleton ([] : WellNestedMCFG.Tuple α)).subset
    intro out ho
    exact List.length_eq_zero_iff.mp ho.1
  | succ r ih =>
    let candidates : Set (WellNestedMCFG.Tuple α) :=
      ⋃ i ∈ (Finset.range (input.length + 1) : Set ℕ),
        (fun out => (input.take i).flatten :: out) ''
          {out | out.length = r ∧ Regroup (input.drop i) out}
    have hc : candidates.Finite :=
      (Finset.range (input.length + 1)).finite_toSet.biUnion
        (fun i _ => (ih (input.drop i)).image _)
    apply hc.subset
    rintro out ⟨hlen, hreg⟩
    cases hreg with
    | nil => simp at hlen
    | @cons front tail result h =>
      have ht : (front ++ tail).take front.length = front := by simp
      have hd : (front ++ tail).drop front.length = tail := by simp
      have hi : front.length ∈ (Finset.range ((front ++ tail).length + 1) : Set ℕ) := by
        simp
        omega
      apply Set.mem_iUnion.mpr
      refine ⟨front.length, Set.mem_iUnion.mpr ⟨hi, ?_⟩⟩
      refine ⟨result, ⟨Nat.succ.inj hlen, ?_⟩, ?_⟩
      · simpa only [hd] using h
      · simp only [ht]

theorem append_empty_input {α : Type*} {input output : WellNestedMCFG.Tuple α}
    (h : Regroup input output) (ho : output ≠ []) (r : ℕ) :
    Regroup (input ++ List.replicate r []) output := by
  induction h with
  | nil => exact False.elim (ho rfl)
  | @cons front tail result h ih =>
    cases result with
    | nil =>
      cases h
      have heq : (front ++ List.replicate r []).flatten = front.flatten := by
        rw [List.flatten_append, List.flatten_replicate_nil, List.append_nil]
      rw [← heq]
      simpa only [List.append_nil] using (Regroup.one (front ++ List.replicate r []))
    | cons w ws =>
      simpa [List.append_assoc] using (Regroup.cons front (ih (by simp)))

end Regroup

/-- Insert all components of the second tuple into gap `i` of the first. -/
def insertTuple {α : Type*} (u v : WellNestedMCFG.Tuple α) (i : ℕ) : WellNestedMCFG.Tuple α :=
  u.take i ++ v ++ u.drop i

theorem flatten_insertTuple_perm {α : Type*} (u v : WellNestedMCFG.Tuple α) (i : ℕ) :
    (insertTuple u v i).flatten.Perm (u.flatten ++ v.flatten) := by
  have h : (v.flatten ++ (u.drop i).flatten).Perm
      ((u.drop i).flatten ++ v.flatten) := List.perm_append_comm
  have h' := h.append_left (u.take i).flatten
  have heq : (u.take i).flatten ++ (u.drop i).flatten = u.flatten := by
    rw [← List.flatten_append, List.take_append_drop]
  unfold insertTuple
  rw [List.flatten_append, List.flatten_append, List.append_assoc]
  simpa only [← List.append_assoc, heq] using h'

end WellNestedWordProblem.MCFG

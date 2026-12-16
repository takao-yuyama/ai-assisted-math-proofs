import Mathlib.Logic.Equiv.Fin.Rotate

/-! Coordinates of letters in a finite power of a word. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.RepeatedPhases

variable {A : Type*}

abbrev repeated (w : List A) (d : ℕ) := (List.replicate d w).flatten

theorem length (w : List A) (d : ℕ) : (repeated w d).length = d * w.length := by
  simp [repeated, List.sum_replicate_nat]

/-- A position consists of a whole lap and a position in the base word. -/
def position (w : List A) (d : ℕ) : Fin d × Fin w.length ≃ Fin (repeated w d).length :=
  finProdFinEquiv.trans (finCongr (length w d).symm)

theorem position_val (w : List A) (d : ℕ) (n : Fin d) (k : Fin w.length) :
    (position w d (n, k)).val = n.val * w.length + k.val := by
  change k.val + w.length * n.val = _
  ac_rfl

private theorem split_at_lap (w : List A) {d : ℕ} (n : Fin d) :
    repeated w d = repeated w n.val ++ (w ++ repeated w (d - n.val - 1)) := by
  have eq : n.val + (d - n.val - 1 + 1) = d := by have := n.isLt; omega
  unfold repeated
  have split : List.replicate d w =
      List.replicate n.val w ++ (w :: List.replicate (d - n.val - 1) w) := by
    rw [← List.replicate_succ, List.replicate_append_replicate, eq]
  rw [split, List.flatten_append, List.flatten_cons]

theorem take_position (w : List A) {d : ℕ} (n : Fin d) (k : Fin w.length) :
    (repeated w d).take (position w d (n, k)).val =
      repeated w n.val ++ w.take k.val := by
  rw [position_val, split_at_lap w n, ← length w n.val, List.take_length_add_append,
    List.take_append_of_le_length k.isLt.le]

theorem get_position (w : List A) {d : ℕ} (n : Fin d) (k : Fin w.length) :
    (repeated w d).get (position w d (n, k)) = w.get k := by
  have slot := (position w d (n, k)).isLt
  have eq := congrArg (fun p : List A => p[(position w d (n, k)).val]?) (split_at_lap w n)
  rw [List.getElem?_append_right (by rw [position_val, length]; omega)] at eq
  have rem : (position w d (n, k)).val - (repeated w n.val).length = k.val := by
    rw [position_val, length]; omega
  rw [rem, List.getElem?_append_left k.isLt, List.getElem?_eq_getElem slot,
    List.getElem?_eq_getElem k.isLt] at eq
  exact Option.some.inj eq

theorem rotate_val {d : ℕ} (q : Fin d) : (finRotate d q).val = (q.val + 1) % d := by
  cases d with
  | zero => exact q.elim0
  | succ d =>
    rw [coe_finRotate]
    split
    · rename_i h
      subst q
      simp
    · rename_i h
      exact (Nat.mod_eq_of_lt (Nat.succ_lt_succ (Fin.val_lt_last h))).symm

/-- Reducing a cyclic position modulo the length of one lap
commutes with taking the next position. -/
theorem rotate_mod {n d : ℕ} (q : Fin d) (multiple : n ∣ d) :
    (finRotate d q).val % n = (q.val % n + 1) % n := by
  rw [rotate_val, Nat.mod_mod_of_dvd _ multiple]
  rw [Nat.add_comm (q.val % n), Nat.add_mod_mod, Nat.add_comm 1 q.val]

end WellNestedWordProblem.RelativeSurfaceMaps.RepeatedPhases

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.RepeatedPhases.take_position
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.RepeatedPhases.get_position
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.RepeatedPhases.rotate_mod

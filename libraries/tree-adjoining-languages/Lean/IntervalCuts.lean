import Std

/-!
The divided-column estimate used in the marked-word substitution argument.
Rows may use any permutation of the columns. A bit records membership of
the marked position in the selected constituent.
-/

namespace TreeAdjoiningLanguages.IntervalCuts

def lastBit : Bool → List Bool → Bool
  | first, [] => first
  | _, b :: bs => lastBit b bs

def changes : Bool → List Bool → Nat
  | _, [] => 0
  | prev, b :: bs => (if prev = b then 0 else 1) + changes b bs

theorem changes_append (prev : Bool) (xs ys : List Bool) :
    changes prev (xs ++ ys) = changes prev xs + changes (lastBit prev xs) ys := by
  induction xs generalizing prev with
  | nil => simp [changes, lastBit]
  | cons b bs ih =>
    simp only [List.cons_append, changes, lastBit, ih]
    omega

theorem constant_of_zero (prev : Bool) (xs : List Bool)
    (h : changes prev xs = 0) : ∀ b ∈ xs, b = prev := by
  induction xs generalizing prev with
  | nil => simp
  | cons c cs ih =>
    simp only [changes] at h
    by_cases eq : prev = c
    · subst c
      simp at h
      intro b hb
      rcases List.mem_cons.mp hb with same | later
      · exact same
      · exact ih prev h b later
    · simp [eq] at h

theorem mixed_row_forces_change (prev : Bool) (xs : List Bool)
    (ht : true ∈ xs) (hf : false ∈ xs) : 1 ≤ changes prev xs := by
  by_cases zero : changes prev xs = 0
  · have all := constant_of_zero prev xs zero
    have impossible : true = false := (all true ht).trans (all false hf).symm
    contradiction
  · omega

theorem all_mixed_rows_force_changes (prev : Bool) (rows : List (List Bool))
    (mixed : ∀ row ∈ rows, true ∈ row ∧ false ∈ row) :
    rows.length ≤ changes prev rows.flatten := by
  induction rows generalizing prev with
  | nil => simp
  | cons row rest ih =>
    have first := mixed row (by simp)
    have tail : ∀ r ∈ rest, true ∈ r ∧ false ∈ r :=
      fun r hr => mixed r (List.mem_cons_of_mem _ hr)
    have a := mixed_row_forces_change prev row first.1 first.2
    have b := ih (lastBit prev row) tail
    rw [List.flatten_cons, changes_append, List.length_cons]
    omega

variable {Row Col : Type}

def columnBits (rows : List Row) (bit : Row → Col → Bool) (c : Col) : List Bool :=
  rows.map fun r => bit r c

def traversal (rows : List Row) (order : Row → List Col)
    (bit : Row → Col → Bool) : List Bool :=
  (rows.map fun r => (order r).map (bit r)).flatten

def Monochrome (rows : List Row) (bit : Row → Col → Bool) (c : Col) (v : Bool) : Prop :=
  ∀ r ∈ rows, bit r c = v

theorem no_opposite_columns (rows : List Row) (cols : List Col)
    (order : Row → List Col) (bit : Row → Col → Bool)
    (visits : ∀ r ∈ rows, (order r).Perm cols)
    (few : changes false (traversal rows order bit) < rows.length) :
    ¬ ((∃ c ∈ cols, Monochrome rows bit c true) ∧
       (∃ c ∈ cols, Monochrome rows bit c false)) := by
  rintro ⟨⟨c, hc, tc⟩, ⟨d, hd, fd⟩⟩
  have mixed : ∀ row ∈ rows.map (fun r => (order r).map (bit r)),
      true ∈ row ∧ false ∈ row := by
    intro row member
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp member
    exact ⟨List.mem_map.mpr ⟨c, (visits r hr).mem_iff.mpr hc, tc r hr⟩,
           List.mem_map.mpr ⟨d, (visits r hr).mem_iff.mpr hd, fd r hr⟩⟩
  have lower := all_mixed_rows_force_changes false _ mixed
  simp only [List.length_map] at lower
  exact (Nat.not_le_of_lt few) lower

def divided (rows : List Row) (bit : Row → Col → Bool) (c : Col) : Bool :=
  let bits := columnBits rows bit c
  bits.contains true && bits.contains false

def mass (rows : List Row) (columns : List Col) (bit : Row → Col → Bool)
    (value : Bool) : Nat :=
  (columns.map fun c => (columnBits rows bit c).count value).sum

theorem limit_mass_without_pure (rows : List Row) (cols : List Col)
    (bit : Row → Col → Bool) (v : Bool)
    (noPure : ¬ ∃ c ∈ cols, Monochrome rows bit c v) :
    mass rows cols bit v ≤ cols.countP (divided rows bit) * rows.length := by
  induction cols with
  | nil => simp [mass]
  | cons c cs ih =>
    have none : ¬ Monochrome rows bit c v := fun h => noPure ⟨c, by simp, h⟩
    have next : ¬ ∃ d ∈ cs, Monochrome rows bit d v := by
      rintro ⟨d, hd, h⟩
      exact noPure ⟨d, List.mem_cons_of_mem _ hd, h⟩
    have small := ih next
    have localBound : (columnBits rows bit c).count v ≤ rows.length := by
      simpa [columnBits] using List.count_le_length (a := v) (l := columnBits rows bit c)
    simp only [mass, List.map_cons, List.sum_cons] at small ⊢
    rw [List.countP_cons]
    by_cases split : divided rows bit c = true
    · simp only [split, ite_true, Nat.add_mul, Nat.one_mul]
      omega
    · have noHit : (columnBits rows bit c).count v = 0 := by
        apply Classical.byContradiction
        intro nonzero
        have member : v ∈ columnBits rows bit c := List.count_pos_iff.mp (show 0 < (columnBits rows bit c).count v by omega)
        have opposite : (!v) ∈ columnBits rows bit c := by
          apply Classical.byContradiction
          intro absent
          apply none
          intro r hr
          have present : bit r c ∈ columnBits rows bit c :=
            List.mem_map.mpr ⟨r, hr, rfl⟩
          cases v <;> cases h : bit r c <;> simp_all
        cases v <;> simp_all [divided]
      simpa [split, noHit] using small

theorem divided_column_bound (rows : List Row) (cols : List Col)
    (order : Row → List Col) (bit : Row → Col → Bool)
    (visits : ∀ r ∈ rows, (order r).Perm cols)
    (few : changes false (traversal rows order bit) < rows.length) :
    min (mass rows cols bit true) (mass rows cols bit false)
      ≤ cols.countP (divided rows bit) * rows.length := by
  classical
  have h := no_opposite_columns rows cols order bit visits few
  by_cases anyTrue : ∃ c ∈ cols, Monochrome rows bit c true
  · exact Nat.le_trans (Nat.min_le_right _ _)
      (limit_mass_without_pure rows cols bit false (fun pureFalse => h ⟨anyTrue, pureFalse⟩))
  · exact Nat.le_trans (Nat.min_le_left _ _)
      (limit_mass_without_pure rows cols bit true anyTrue)

/- Sampling marked cells can only remove transitions. -/
theorem change_initial (a b : Bool) (xs : List Bool) :
    changes a xs ≤ (if a = b then 0 else 1) + changes b xs := by
  cases xs with
  | nil => simp [changes]
  | cons c cs =>
    cases a <;> cases b <;> cases c <;> simp [changes] <;> omega

theorem changes_sublist {xs ys : List Bool} (h : xs.Sublist ys) (prev : Bool) :
    changes prev xs ≤ changes prev ys := by
  induction h generalizing prev with
  | slnil => simp
  | cons b h ih =>
    exact Nat.le_trans (change_initial prev b _) (Nat.add_le_add_left (ih b) _)
  | cons_cons b h ih =>
    exact Nat.add_le_add_left (ih b) _

theorem repeated_bit_bound (prev v : Bool) (n : Nat) (xs : List Bool) :
    changes prev (List.replicate n v ++ xs) ≤ (if prev = v then 0 else 1) + changes v xs := by
  induction n generalizing prev with
  | zero => simpa using change_initial prev v xs
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append, changes]
    exact Nat.add_le_add_left (by simpa using ih v) _

/-- Lengths of the successive inside and outside stretches, with empty stretches allowed. -/
def intervalBlocks : List (Nat × Nat) → List Bool
  | [] => []
  | (inside, outside) :: rest =>
    List.replicate inside true ++ (List.replicate outside false ++ intervalBlocks rest)

theorem changes_of_intervals (lead : Nat) (segments : List (Nat × Nat)) :
    changes false (List.replicate lead false ++ intervalBlocks segments) ≤ 2 * segments.length := by
  have dropLead := repeated_bit_bound false false lead (intervalBlocks segments)
  simp at dropLead
  apply Nat.le_trans dropLead
  clear dropLead
  induction segments with
  | nil => simp [intervalBlocks, changes]
  | cons pair rest ih =>
    obtain ⟨n,m⟩ := pair
    have first := repeated_bit_bound false true n (List.replicate m false ++ intervalBlocks rest)
    have second := repeated_bit_bound true false m (intervalBlocks rest)
    simp only [intervalBlocks, List.length_cons]
    simp at first second
    omega

theorem mass_cons_row (r : Row) (rs : List Row) (cols : List Col)
    (bit : Row → Col → Bool) (v : Bool) :
    mass (r :: rs) cols bit v = (cols.map (bit r)).count v + mass rs cols bit v := by
  induction cols with
  | nil => simp [mass]
  | cons c cs ih =>
    simp only [mass, List.map_cons, List.sum_cons] at ih ⊢
    simp only [columnBits, List.map_cons, List.count_cons] at ih ⊢
    omega

theorem mass_eq_traversal_count (rows : List Row) (cols : List Col)
    (order : Row → List Col) (bit : Row → Col → Bool) (v : Bool)
    (visits : ∀ r ∈ rows, (order r).Perm cols) :
    mass rows cols bit v = (traversal rows order bit).count v := by
  induction rows with
  | nil =>
    induction cols with
    | nil => simp [mass, traversal]
    | cons c cs ih => simpa [mass, traversal, columnBits] using ih
  | cons r rs ih =>
    have perm := ((visits r (by simp)).map (bit r)).count_eq v
    have tail := ih (fun q hq => visits q (List.mem_cons_of_mem _ hq))
    rw [mass_cons_row, tail, ← perm]
    simp [traversal]

/-- Only the marked letters are sampled. The input word has at most k inside intervals. -/
theorem marked_interval_bound (rows : List Row) (cols : List Col)
    (order : Row → List Col) (bit : Row → Col → Bool)
    (visits : ∀ r ∈ rows, (order r).Perm cols)
    (lead k : Nat) (segments : List (Nat × Nat)) (width : segments.length ≤ k)
    (enoughRows : 2 * k < rows.length)
    (sample : (traversal rows order bit).Sublist (List.replicate lead false ++ intervalBlocks segments)) :
    min ((traversal rows order bit).count true) ((traversal rows order bit).count false)
      ≤ cols.countP (divided rows bit) * rows.length := by
  have first := changes_sublist sample false
  have second := changes_of_intervals lead segments
  have few : changes false (traversal rows order bit) < rows.length := by omega
  rw [← mass_eq_traversal_count rows cols order bit true visits,
      ← mass_eq_traversal_count rows cols order bit false visits]
  exact divided_column_bound rows cols order bit visits few

end TreeAdjoiningLanguages.IntervalCuts

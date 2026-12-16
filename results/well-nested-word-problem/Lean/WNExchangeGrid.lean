import WNExchangePositions
import IntervalCuts
import Mathlib.Data.List.FinRange

/-! The row-by-row isolation in the commutation test of §2. A good column has
no partially selected cell. There is a pair of adjacent rows in a good column
on which all letters of the two occurrences are selected in opposite ways. -/
namespace WellNestedWordProblem.Exchange.Grid
open TreeAdjoiningLanguages.IntervalCuts

def Mixed (xs : List Bool) : Prop := true ∈ xs ∧ false ∈ xs

theorem changes_layout (pre : Nat) (spans : List (Nat × Nat × Nat)) :
    changes false (List.replicate pre false ++ spans.flatMap
        (fun p => List.replicate p.2.1 true ++ List.replicate p.2.2 false))
      ≤ 2 * spans.length := by
  have eq : spans.flatMap (fun p => List.replicate p.2.1 true ++ List.replicate p.2.2 false) =
      intervalBlocks (spans.map Prod.snd) := by
    induction spans with
    | nil => rfl
    | cons p ps ih => simp [intervalBlocks,ih,List.append_assoc]
  rw [eq]
  simpa using changes_of_intervals pre (spans.map Prod.snd)

private theorem mixed_count (marks : α → List Bool) (ls : List α) (prev : Bool) :
    (ls.filter (fun a => decide (true ∈ marks a ∧ false ∈ marks a))).length ≤
      changes prev (ls.flatMap marks) := by
  induction ls generalizing prev with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons,changes_append]
    have h := ih (lastBit prev (marks a))
    by_cases m : true ∈ marks a ∧ false ∈ marks a
    · rw [List.filter_cons_of_pos (by simpa only [decide_eq_true_eq] using m),List.length_cons]
      have := mixed_row_forces_change prev _ m.1 m.2; omega
    · rw [List.filter_cons_of_neg (by simpa only [decide_eq_true_eq] using m)]; omega

private theorem pure_of_not_mixed {xs : List Bool} {b : Bool}
    (one : b ∈ xs) (pure : ¬ Mixed xs) : ∀ v ∈ xs, v = b := by
  intro v hv
  cases b <;> cases v <;> simp_all [Mixed]

private theorem samples_sublist (keys : List α) (flags : α → List Bool) (bit : α → Bool)
    (actual : ∀ a, bit a ∈ flags a) : (keys.map bit).Sublist (keys.flatMap flags) := by
  induction keys with
  | nil => exact .slnil
  | cons a ks ih =>
    exact (List.singleton_sublist.mpr (actual a)).append ih

/-- Row traversals may be reversed independently, as in the snake path.
The mask is required to be a union of at most k intervals in the actual
fully expanded word. Votes are the bits at one marked position per cell. -/
theorem isolate {s m k : Nat} (order : Fin (s+1) → List (Fin m))
    (visits : ∀ r, (order r).Perm (List.finRange m))
    (flags : Fin (s+1) → Fin m → List Bool) (bit : Fin (s+1) → Fin m → Bool)
    (actual : ∀ r c, bit r c ∈ flags r c)
    (pre : Nat) (spans : List (Nat × Nat × Nat)) (width : spans.length ≤ k)
    (mask : ((List.finRange (s+1)).flatMap (fun r => (order r).flatMap (flags r))) =
      List.replicate pre false ++ spans.flatMap
        (fun p => List.replicate p.2.1 true ++ List.replicate p.2.2 false))
    (manyRows : 2*k < s+1)
    (selected : 2*k*(s+1) < mass (List.finRange (s+1)) (List.finRange m) bit true)
    (outside : 2*k*(s+1) < mass (List.finRange (s+1)) (List.finRange m) bit false) :
    ∃ c : Fin m, ∃ i : Fin s, bit i.castSucc c ≠ bit i.succ c ∧
      (∀ r, ∀ z ∈ flags r c, z = bit r c) := by
  classical
  let rows := List.finRange (s+1)
  let cols := List.finRange m
  let keys := rows.flatMap (fun r => (order r).map (fun c => (r,c)))
  let read : Fin (s+1) × Fin m → List Bool := fun p => flags p.1 p.2
  let sample : Fin (s+1) × Fin m → Bool := fun p => bit p.1 p.2
  have arrive (r : Fin (s+1)) (c : Fin m) : (r,c) ∈ keys := by
    apply List.mem_flatMap.mpr
    exact ⟨r,List.mem_finRange _,List.mem_map.mpr ⟨c,(visits r).mem_iff.mpr (List.mem_finRange _),rfl⟩⟩
  have shape : keys.flatMap read = rows.flatMap (fun r => (order r).flatMap (flags r)) := by
    simp [keys,read,List.flatMap_assoc,List.flatMap_map]
  have allBound : changes false (keys.flatMap read) ≤ 2*k := by
    rw [shape,mask]
    exact (changes_layout _ _).trans (Nat.mul_le_mul_left 2 width)
  have markedBound : changes false (traversal rows order bit) < rows.length := by
    have sub := samples_sublist keys read sample (fun p => actual p.1 p.2)
    have e : keys.map sample = traversal rows order bit := by
      simp [keys,rows,sample,traversal,List.map_map,Function.comp_def,List.flatMap_def]
    rw [←e]
    exact (changes_sublist sub false).trans_lt (allBound.trans_lt (by simpa [rows] using manyRows))
  have plenty := divided_column_bound rows cols order bit (fun r _ => visits r) markedBound
  let bad := keys.filter (fun p => decide (true ∈ read p ∧ false ∈ read p))
  have bound : bad.length ≤ 2*k := (mixed_count read keys false).trans allBound
  have clean : ∃ c ∈ cols, divided rows bit c = true ∧ ∀ r, ¬Mixed (flags r c) := by
    by_contra! missing
    have cover : cols.filter (divided rows bit) ⊆ bad.map Prod.snd := by
      intro c hc
      obtain ⟨hc,split⟩ := List.mem_filter.mp hc
      obtain ⟨r,hr⟩ := missing c hc split
      exact List.mem_map.mpr ⟨(r,c),List.mem_filter.mpr ⟨arrive r c,by simpa only [read,decide_eq_true_eq,Mixed] using hr⟩,rfl⟩
    have card := ((List.nodup_finRange m).filter (divided rows bit)).length_le_of_subset cover
    rw [List.length_map,←List.countP_eq_length_filter] at card
    have hc := (Nat.mul_le_mul_right (s+1) (card.trans bound))
    have small : min (mass rows cols bit true) (mass rows cols bit false) ≤ 2*k*(s+1) :=
      plenty.trans (by simpa only [rows,cols,List.length_finRange] using hc)
    exact (not_le_of_gt (lt_min selected outside)) small
  obtain ⟨c,_,div,allpure⟩ := clean
  have differing : ∃ i : Fin s, bit i.castSucc c ≠ bit i.succ c := by
    by_contra! h
    have same (r : Fin (s+1)) : bit r c = bit 0 c := by
      induction r using Fin.induction with
      | zero => rfl
      | succ i ih => exact (h i).symm.trans ih
    have he : columnBits rows bit c = List.replicate (s+1) (bit 0 c) := by
      simp [columnBits,rows,same]
    simp only [divided,he] at div
    cases bit 0 c <;> simp at div
  obtain ⟨i,hi⟩ := differing
  exact ⟨c,i,hi,fun r => pure_of_not_mixed (actual _ _) (allpure r)⟩

#print axioms isolate

end WellNestedWordProblem.Exchange.Grid

import Std

namespace TreeAdjoiningLanguages.MarkedSubstitution

/-- Number of marked letters at a leaf of a binary head-grammar parse is at most two. -/
inductive MarkTree where
  | leaf (weight : Fin 3)
  | fork (left right : MarkTree)

def weight : MarkTree → Nat
  | .leaf n => n.val
  | .fork x y => weight x + weight y

inductive Below : MarkTree → MarkTree → Prop where
  | self (x : MarkTree) : Below x x
  | left {x y u} : Below x u → Below (.fork x y) u
  | right {x y u} : Below y u → Below (.fork x y) u

theorem pick_below_half (t : MarkTree) (total : Nat) (big : 4 < total)
    (above : total < 2 * weight t) :
    ∃ u, Below t u ∧ 2 * weight u ≤ total ∧ total < 4 * weight u := by
  induction t with
  | leaf n =>
    simp only [weight] at above
    have := n.isLt
    omega
  | fork x y xrec yrec =>
    simp only [weight] at above
    by_cases larger : weight y ≤ weight x
    · by_cases stop : 2 * weight x ≤ total
      · exact ⟨x, .left (.self x), stop, by omega⟩
      · obtain ⟨u, hx, l, h⟩ := xrec (by omega)
        exact ⟨u, .left hx, l, h⟩
    · by_cases stop : 2 * weight y ≤ total
      · exact ⟨y, .right (.self y), stop, by omega⟩
      · obtain ⟨u, hy, l, h⟩ := yrec (by omega)
        exact ⟨u, .right hy, l, h⟩

variable {Row Col Off Letter : Type}

/-- One table cell, before concatenating the uniform-width cells into a word.
Membership of each letter in the chosen component intervals is read at its offset. -/
def hybrid (inside : Row → Col → Off → Bool) (x y : Col → Bool)
    (code : Row → Col → Bool → Off → Letter) (r : Row) (c : Col) (s : Off) : Letter :=
  if inside r c s then code r c (x c) s else code r c (y c) s

def hybridBit (inside : Row → Col → Off → Bool) (mark : Off)
    (x y : Col → Bool) (r : Row) (c : Col) : Bool :=
  if inside r c mark then x c else y c

/-- A recorded cut-cell bit makes arbitrary cuts through the interior harmless. -/
theorem hybrid_is_encoded (inside : Row → Col → Off → Bool) (mark : Off)
    (x y : Col → Bool) (code : Row → Col → Bool → Off → Letter)
    (agrees : ∀ r c s, inside r c s ≠ inside r c mark → x c = y c)
    (r : Row) (c : Col) (s : Off) :
    hybrid inside x y code r c s = code r c (hybridBit inside mark x y r c) s := by
  unfold hybrid hybridBit
  by_cases h : inside r c s = inside r c mark
  · rw [h]; cases inside r c mark <;> rfl
  · rw [agrees r c s h]; simp

/-- If the hybrid table is a legal identity word, its bits are constant down each
column. The two source bits must then agree on every column split by the constituent. -/
theorem split_agrees (inside : Row → Col → Off → Bool) (mark : Off)
    (x y : Col → Bool) (c : Col) (rin rout : Row)
    (atIn : inside rin c mark = true) (atOut : inside rout c mark = false)
    (closed : hybridBit inside mark x y rin c = hybridBit inside mark x y rout c) :
    x c = y c := by
  simpa [hybridBit, atIn, atOut] using closed

/-- A template specifies the fixed bits of all the words assigned one record. -/
def matching : List (Option Bool) → List (List Bool)
  | [] => [[]]
  | none :: cs =>
    (matching cs).map (false :: ·) ++ (matching cs).map (true :: ·)
  | some b :: cs => (matching cs).map (b :: ·)

def Fits : List (Option Bool) → List Bool → Prop
  | [], [] => True
  | none :: cs, _ :: xs => Fits cs xs
  | some b :: cs, x :: xs => b = x ∧ Fits cs xs
  | _, _ => False

theorem fits_mem (cs : List (Option Bool)) (xs : List Bool) (ok : Fits cs xs) :
    xs ∈ matching cs := by
  induction cs generalizing xs with
  | nil => cases xs <;> simp_all [Fits, matching]
  | cons b bs ih =>
    cases b with
    | none =>
      cases xs with
      | nil => contradiction
      | cons x xs => cases x <;> simp_all [Fits, matching]
    | some b =>
      cases xs with
      | nil => contradiction
      | cons x xs =>
        obtain ⟨rfl, tail⟩ := ok
        exact List.mem_map.mpr ⟨xs, ih xs tail, rfl⟩

theorem matching_size (cs : List (Option Bool)) :
    (matching cs).length = 2 ^ cs.count none := by
  induction cs with
  | nil => simp [matching]
  | cons b cs ih =>
    cases b with
    | none => simp [matching, ih, Nat.pow_succ, Nat.mul_two]
    | some b => simp [matching, ih]

theorem record_capacity (record : List (List Bool)) (distinct : record.Nodup)
    (cs : List (Option Bool)) (h : ∀ x ∈ record, Fits cs x) :
    record.length ≤ 2 ^ cs.count none := by
  rw [← matching_size]
  exact distinct.length_le_of_subset (fun _ hx => fits_mem _ _ (h _ hx))

end TreeAdjoiningLanguages.MarkedSubstitution


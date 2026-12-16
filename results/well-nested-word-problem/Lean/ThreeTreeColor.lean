import ThreeTreeSeparation

/-! Telescoping and counting on a complete regular rooted tree.
A vertex is its reverse path from the root. Its children are i :: v, for 0 ≤ i < b. -/

namespace WellNestedWordProblem.ThreeTree

abbrev Vertex := List Nat

def bit (b : Bool) : Nat := if b then 1 else 0

def rsum (l : List α) (f : α → Rat) : Rat := (l.map f).sum
def nsum (l : List α) (f : α → Nat) : Nat := (l.map f).sum

@[simp] theorem rsum_nil (f : α → Rat) : rsum [] f = 0 := rfl
@[simp] theorem rsum_cons (x : α) (l : List α) (f : α → Rat) :
    rsum (x::l) f = f x + rsum l f := rfl
@[simp] theorem nsum_nil (f : α → Nat) : nsum [] f = 0 := rfl
@[simp] theorem nsum_cons (x : α) (l : List α) (f : α → Nat) :
    nsum (x::l) f = f x + nsum l f := rfl

theorem rsum_add (l : List α) (f g : α → Rat) :
    rsum l (fun x => f x+g x) = rsum l f + rsum l g := by
  induction l with
  | nil => simp [Rat.zero_add]
  | cons x l ih => simp [ih]; grind

theorem rsum_mul (l : List α) (f : α → Rat) (q : Rat) :
    rsum l (fun x => f x*q) = rsum l f * q := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih]; grind

theorem rsum_const (l : List α) (q : Rat) : rsum l (fun _ => q) = (l.length : Rat)*q := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih, Rat.natCast_add]; grind

theorem nsum_add (l : List α) (f g : α → Nat) :
    nsum l (fun x => f x+g x) = nsum l f + nsum l g := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih]; omega

theorem nsum_mul (l : List α) (f : α → Nat) (q : Nat) :
    nsum l (fun x => q*f x) = q*nsum l f := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih, Nat.mul_add]

theorem nsum_const (l : List α) (q : Nat) : nsum l (fun _ => q) = l.length*q := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih, Nat.succ_mul]; omega

theorem nsum_rsum (l : List α) (f : α → Nat) : (nsum l f : Rat) = rsum l (fun i => (f i : Rat)) := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih, Rat.natCast_add]

theorem nsum_le (l : List α) {f g : α → Nat} (le : ∀ i ∈ l, f i ≤ g i) : nsum l f ≤ nsum l g := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [nsum_cons]
    exact Nat.add_le_add (le x (by simp)) (ih (fun i hi => le i (by simp [hi])))

theorem rsum_le (l : List α) {f g : α → Rat} (le : ∀ i ∈ l, f i ≤ g i) : rsum l f ≤ rsum l g := by
  induction l with
  | nil => exact Rat.le_refl
  | cons x l ih =>
    simp only [rsum_cons]
    have a := le x (by simp)
    have b := ih (fun i hi => le i (by simp [hi]))
    grind

theorem rsum_eq (l : List α) {f g : α → Rat} (eqn : ∀ i ∈ l, f i = g i) : rsum l f = rsum l g :=
  Rat.le_antisymm (rsum_le _ (fun i hi => by rw [eqn i hi]; exact Rat.le_refl))
    (rsum_le _ (fun i hi => by rw [eqn i hi]; exact Rat.le_refl))

theorem length_flatMap_eq (l : List α) (f : α → List β) : (l.flatMap f).length = nsum l (fun x => (f x).length) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih]

theorem digitSum_append (b : Nat) (l r : List Digit) : digitSum b (l++r) = digitSum b l+digitSum b r := by
  induction l with
  | nil => simp [digitSum, Rat.zero_add]
  | cons d l ih =>
    change d.value b + digitSum b (l++r) = (d.value b + digitSum b l)+_
    rw [ih, Rat.add_assoc]

theorem digitSum_flatMap (b : Nat) (l : List α) (f : α → List Digit) :
    digitSum b (l.flatMap f) = rsum l (fun i => digitSum b (f i)) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [digitSum_append, ih]

/-- A single signed unit for a change of color from u to v. -/
def transition (d : Nat) (u v : Bool) : List Digit := if u = v then [] else [⟨d,v⟩]

theorem transition_value (b d : Nat) (u v : Bool) :
    digitSum b (transition d u v) = ((bit v : Rat)-(bit u : Rat))*weight b d := by
  cases u <;> cases v <;> simp [transition, bit, digitSum, Digit.value] <;> grind

theorem transition_le (d : Nat) {u v pu pv : Bool} (agree : pu = false → pv = false → u = v) :
    (transition d u v).length ≤ bit pu + bit pv := by
  cases pu <;> cases pv <;> cases u <;> cases v <;> simp_all [transition, bit]

/-- Changes of color on edges, at their absolute depths. -/
def edgeDigits (b : Nat) (color : Vertex → Bool) : Nat → Nat → Vertex → List Digit
  | 0, _, _ => []
  | h+1, d, v => (List.range b).flatMap (fun i =>
      transition (d+1) (color v) (color (i::v)) ++ edgeDigits b color h (d+1) (i::v))

def specials (b : Nat) (bad : Vertex → Bool) : Nat → Vertex → Nat
  | 0, v => bit (bad v)
  | h+1, v => bit (bad v) + nsum (List.range b) (fun i => specials b bad h (i::v))

/-- The total weight of the b^h leaves below v, weighted by their supplied fractions. -/
def mass (b : Nat) (fraction : Vertex → Rat) : Nat → Nat → Vertex → Rat
  | 0, d, v => fraction v * weight b d
  | h+1, d, v => rsum (List.range b) (fun i => mass b fraction h (d+1) (i::v))

/-- Each changing edge is incident with a marked endpoint. Charging incidences bounds
the count without a restriction on where the marked vertices occur in the tree. -/
theorem edge_count (b : Nat) (color bad : Vertex → Bool)
    (agree : ∀ v i, i < b → bad v = false → bad (i::v) = false → color v = color (i::v))
    (h d : Nat) (v : Vertex) :
    (edgeDigits b color h d v).length + bit (bad v) ≤ (b+1)*specials b bad h v := by
  induction h generalizing d v with
  | zero =>
    simp only [edgeDigits, List.length_nil, Nat.zero_add, specials, Nat.succ_mul]
    omega
  | succ h ih =>
    let l := List.range b
    let z := bit (bad v)
    let pieces := fun i => transition (d+1) (color v) (color (i::v)) ++ edgeDigits b color h (d+1) (i::v)
    have each (i : Nat) (mem : i ∈ l) :
        (pieces i).length ≤ z + (b+1)*specials b bad h (i::v) := by
      have e := transition_le (d+1) (agree v i (List.mem_range.mp mem))
      have child := ih (d+1) (i::v)
      simp only [pieces, List.length_append]
      change (transition _ _ _).length ≤ z+_ at e
      omega
    have all := nsum_le l each
    rw [nsum_add, nsum_const, nsum_mul, show l.length = b from List.length_range] at all
    change (l.flatMap pieces).length + z ≤ (b+1)*(z+_)
    rw [length_flatMap_eq, Nat.mul_add, Nat.succ_mul b z]
    dsimp only [l] at all ⊢
    omega

theorem branch_weight {b : Nat} (hb : 0 < b) (d : Nat) :
    (b : Rat)*weight b (d+1) = weight b d := by
  have pos := denominator_pos hb d
  have child := denominator_pos hb (d+1)
  have id : denominator b (d+1) = (b : Rat)*denominator b d := by
    simp [denominator, Nat.pow_succ, Rat.natCast_mul, Rat.mul_comm]
  have A : weight b d * denominator b d = 1 := Rat.div_mul_cancel (Rat.ne_of_gt pos)
  have B : weight b (d+1) * denominator b (d+1) = 1 := Rat.div_mul_cancel (Rat.ne_of_gt child)
  rw [id] at B
  apply Rat.le_antisymm
  · apply Rat.le_of_mul_le_mul_right _ pos
    grind
  · apply Rat.le_of_mul_le_mul_right _ pos
    grind

theorem telescoping {b : Nat} (hb : 0 < b) (color : Vertex → Bool) (h d : Nat) (v : Vertex) :
    mass b (fun x => (bit (color x) : Rat)) h d v =
      (bit (color v) : Rat)*weight b d + digitSum b (edgeDigits b color h d v) := by
  induction h generalizing d v with
  | zero => simp [mass, edgeDigits, digitSum, Rat.add_zero]
  | succ h ih =>
    let l := List.range b
    let w := weight b (d+1)
    let c := (bit (color v) : Rat)
    let value := fun i => digitSum b (transition (d+1) (color v) (color (i::v)) ++ edgeDigits b color h (d+1) (i::v))
    have eqs (i : Nat) (_ : i ∈ l) :
        mass b (fun x => (bit (color x) : Rat)) h (d+1) (i::v) = c*w + value i := by
      rw [ih]
      simp only [value, digitSum_append, transition_value, c, w]
      grind
    change rsum l _ = _ + digitSum b (l.flatMap _)
    rw [rsum_eq l eqs, rsum_add, rsum_const, digitSum_flatMap]
    have bw := branch_weight hb d
    change (b : Rat)*w = weight b d at bw
    have len : l.length = b := List.length_range
    change (l.length : Rat)*(c*w) + rsum l value = c*weight b d + rsum l value
    rw [len]
    grind

theorem leaf_error {b : Nat} (hb : 0 < b) (f g : Vertex → Rat) (bad : Vertex → Bool)
    (localBound : ∀ v, f v ≤ g v+(bit (bad v) : Rat)) (h d : Nat) (v : Vertex) :
    mass b f h d v ≤ mass b g h d v + (specials b bad h v : Rat)*weight b (d+h) := by
  induction h generalizing d v with
  | zero =>
    simp only [mass, Nat.add_zero, specials]
    have := Rat.mul_le_mul_of_nonneg_right (localBound v) (Rat.le_of_lt (weight_pos hb d))
    grind
  | succ h ih =>
    let l := List.range b
    let w := weight b (d+(h+1))
    let G := fun i => mass b g h (d+1) (i::v)
    let S := fun i => specials b bad h (i::v)
    have each (i : Nat) (_ : i ∈ l) :
        mass b f h (d+1) (i::v) ≤ G i+(S i : Rat)*w := by
      have e := ih (d+1) (i::v)
      rw [show d+1+h = d+(h+1) by omega] at e
      exact e
    have sum := rsum_le l each
    rw [rsum_add, rsum_mul, ← nsum_rsum] at sum
    have nonneg : 0 ≤ (bit (bad v) : Rat)*w :=
      Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (weight_pos hb _))
    change _ ≤ rsum l G+(↑(bit (bad v)+nsum l S) : Rat)*w
    rw [Rat.natCast_add, Rat.add_mul]
    change rsum l _ ≤ _ at sum ⊢
    grind

/-- A contour in which only marked vertices may have inconsistent color. -/
structure Colored (b h : Nat) where
  color : Vertex → Bool
  bad : Vertex → Bool
  fraction : Vertex → Rat
  neighbors : ∀ v i, i < b → bad v = false → bad (i::v) = false → color v = color (i::v)
  leafLow : ∀ v, (bit (color v) : Rat) ≤ fraction v + (bit (bad v) : Rat)
  leafHigh : ∀ v, fraction v ≤ (bit (color v) : Rat) + (bit (bad v) : Rat)

def Colored.total {b h : Nat} (t : Colored b h) : Rat := mass b t.fraction h 0 []
def Colored.marked {b h : Nat} (t : Colored b h) : Nat := specials b t.bad h []

theorem weight_zero (b : Nat) : weight b 0 = 1 := by
  unfold weight denominator
  simp only [Nat.pow_zero, Rat.natCast_ofNat]
  simpa using (Rat.div_mul_cancel (a := (1 : Rat)) (b := 1) (by decide))

/-- The weighted leaf mean has a digit sum with at most 1+(b+1)s terms. Its error is
at most s/b^h if s vertices are marked. -/
theorem Colored.sparse {b h : Nat} (hb : 0 < b) (t : Colored b h) :
    ∃ ds : List Digit, ds.length ≤ 1+(b+1)*t.marked ∧
      -((t.marked : Rat)*weight b h) ≤ t.total-digitSum b ds ∧
      t.total-digitSum b ds ≤ (t.marked : Rat)*weight b h := by
  let root := transition 0 false (t.color [])
  let edges := edgeDigits b t.color h 0 []
  let digits := root++edges
  have lenroot : root.length ≤ 1 := by cases e : t.color [] <;> simp [root, e, transition]
  have len := edge_count b t.color t.bad t.neighbors h 0 []
  change edges.length + _ ≤ (b+1)*t.marked at len
  refine ⟨digits, ?_, ?_⟩
  · simp only [digits, List.length_append]
    omega
  · let g := fun v => (bit (t.color v) : Rat)
    have lo := leaf_error hb g t.fraction t.bad t.leafLow h 0 []
    have hi := leaf_error hb t.fraction g t.bad t.leafHigh h 0 []
    have eqn := telescoping hb t.color h 0 []
    have rootSum : digitSum b root = (bit (t.color []) : Rat)*weight b 0 := by
      rw [show root = transition 0 false (t.color []) from rfl, transition_value]
      simp [bit]
      grind
    have same : mass b g h 0 [] = digitSum b digits := by
      change mass b g h 0 [] = digitSum b (root++edges)
      rw [digitSum_append, rootSum]
      exact eqn
    rw [same, Nat.zero_add] at lo hi
    change digitSum b digits ≤ t.total + (t.marked : Rat)*weight b h at lo
    change t.total ≤ digitSum b digits + (t.marked : Rat)*weight b h at hi
    grind

/-- Input form convenient for a pair of discrete contours: each mean may have an
additional common-coordinate discrepancy of at most a/2^h. -/
theorem Colored.approx {b h s a C : Nat} (hb : 2 ≤ b) (t : Colored b h) (m : Rat)
    (markedBound : t.marked ≤ s) (lengthBound : 1+(b+1)*s ≤ C) (errorBound : s+a ≤ C)
    (biasLow : -((a : Rat)*weight 2 h) ≤ m-t.total) (biasHigh : m-t.total ≤ (a : Rat)*weight 2 h) :
    Nonempty (Approx b h C m) := by
  obtain ⟨ds, len, lo, hi⟩ := t.sparse (by omega)
  refine ⟨⟨ds, Nat.le_trans len (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ markedBound) _) lengthBound), ?_, ?_⟩⟩
  all_goals
    have bpos := weight_pos (by omega : 0 < b) h
    have m' := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr markedBound) (Rat.le_of_lt bpos)
    have s' := Rat.mul_le_mul_of_nonneg_left (base_bound hb h) (show 0 ≤ (s : Rat) from Rat.natCast_nonneg)
    have c' := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr errorBound)
      (Rat.le_of_lt (weight_pos (by decide : 0 < 2) h))
    simp only [Rat.natCast_add, Rat.add_mul] at c'
    grind

end WellNestedWordProblem.ThreeTree

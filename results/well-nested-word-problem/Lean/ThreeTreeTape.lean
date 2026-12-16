import ThreeTreeColor

/-! Finite binary marks on nonempty contour blocks. All changes are counted on
adjacent letters, and there is no convention to choose at touching interval ends. -/

namespace WellNestedWordProblem.ThreeTree

def jump (x y : Bool) : Nat := if x = y then 0 else 1

def finish (x : Bool) : List Bool → Bool
  | [] => x
  | y::ys => finish y ys

def flips (x : Bool) : List Bool → Nat
  | [] => 0
  | y::ys => jump x y + flips y ys

def walkCost (x : Bool) (xs : List Bool) (y : Bool) : Nat := flips x xs + jump (finish x xs) y

theorem finish_append (x : Bool) (l r : List Bool) : finish x (l++r) = finish (finish x l) r := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih => simp [finish, ih]

theorem flips_append (x : Bool) (l r : List Bool) :
    flips x (l++r) = flips x l + flips (finish x l) r := by
  induction l generalizing x with
  | nil => simp [flips, finish]
  | cons a l ih => simp [flips, finish, ih, Nat.add_assoc]

theorem jump_zero {x y : Bool} (h : jump x y = 0) : x=y := by
  cases x <;> cases y <;> simp_all [jump]

theorem jump_le_one (x y : Bool) : jump x y ≤ 1 := by cases x <;> cases y <;> decide

structure Block where
  first : Bool
  tail : List Bool
  deriving DecidableEq, Repr

def Block.bits (w : Block) : List Bool := w.first :: w.tail
def Block.last (w : Block) : Bool := finish w.first w.tail
def Block.internal (w : Block) : Nat := flips w.first w.tail
def Block.chosen (w : Block) : Nat := nsum w.bits bit
def Block.length (w : Block) : Nat := w.bits.length
def Block.fraction (w : Block) : Rat := (w.chosen : Rat)/(w.length : Rat)

theorem Block.pos (w : Block) : 0 < w.length := by simp [length, bits]
theorem Block.chosen_le (w : Block) : w.chosen ≤ w.length := by
  have high := nsum_le w.bits (f := bit) (g := fun _ => 1) (by intro x _; cases x <;> decide)
  simpa [chosen,length,nsum_const] using high

theorem Block.summary (w : Block) (x : Bool) :
    flips x w.bits = jump x w.first + w.internal ∧ finish x w.bits = w.last := ⟨rfl,rfl⟩

theorem fixed_zero (x : Bool) (l : List Bool) (h : flips x l = 0) :
    finish x l = x ∧ nsum l bit = l.length*bit x := by
  induction l generalizing x with
  | nil => simp [finish]
  | cons a l ih =>
    change jump x a + flips a l = 0 at h
    have eq := jump_zero (show jump x a=0 by omega)
    subst a
    obtain ⟨e,n⟩ := ih x (by omega)
    simp [finish, e, n, Nat.succ_mul]; omega

theorem Block.pure (w : Block) (h : w.internal=0) :
    w.last=w.first ∧ w.chosen = w.length*bit w.first := by
  obtain ⟨e,n⟩ := fixed_zero w.first w.tail h
  refine ⟨e,?_⟩
  simp [chosen, length, bits, n, Nat.succ_mul]
  omega

theorem Block.pure_fraction (w : Block) (h : w.internal=0) : w.fraction=(bit w.first : Rat) := by
  have n := (w.pure h).2
  unfold fraction
  rw [n, Rat.natCast_mul, Rat.mul_comm, Rat.mul_div_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr w.pos))]

theorem Block.fraction_range (w : Block) : 0 ≤ w.fraction ∧ w.fraction ≤ 1 := by
  have pos := Rat.natCast_pos.mpr w.pos
  have lo : 0 ≤ (w.chosen : Rat) := Rat.natCast_nonneg
  have hi := Rat.natCast_le_natCast.mpr w.chosen_le
  have scale : w.fraction*(w.length : Rat) = (w.chosen : Rat) := Rat.div_mul_cancel (Rat.ne_of_gt pos)
  constructor
  · apply Rat.le_of_mul_le_mul_right _ pos
    rw [Rat.zero_mul, scale]; exact lo
  · apply Rat.le_of_mul_le_mul_right _ pos
    rw [Rat.one_mul, scale]; exact hi

/-- A bounded edge-coordinate bias enforces identical colors on a pair of pure
oppositely traversed edge blocks. The bounds may depend on the chosen tree. -/
theorem equal_pure {u v : Block} {N K : Nat} (lu : u.length=N) (lv : v.length=N)
    (small : K<N) (uv : u.chosen ≤ v.chosen+K) (vu : v.chosen ≤ u.chosen+K)
    (pureU : u.internal=0) (pureV : v.internal=0) : u.first=v.first := by
  have U := (u.pure pureU).2
  have V := (v.pure pureV).2
  rw [lu] at U
  rw [lv] at V
  cases eu : u.first <;> cases ev : v.first <;> simp_all [bit] <;> omega

def junction (x y : Bool) : List (Bool × Bool) → Nat
  | [] => jump x y
  | (a,b)::xs => jump x a + junction b y xs

theorem junction_uniform (xs : List (Bool×Bool)) (x y : Bool)
    (matching : ∀ p ∈ xs, p.1=p.2) (none : junction x y xs=0) :
    (∀ p ∈ xs, p.1=x) ∧ y=x := by
  induction xs generalizing x with
  | nil => exact ⟨by simp, (jump_zero none).symm⟩
  | cons p ps ih =>
    obtain ⟨a,b⟩ := p
    have start := jump_zero (show jump x a=0 by change jump x a + _ = 0 at none; omega)
    have eq : a=b := matching (a,b) (by simp)
    subst a
    subst b
    have rest : junction x y ps=0 := by change jump x x + _ = 0 at none; omega
    obtain ⟨all,last⟩ := ih x (fun p hp => matching p (by simp [hp])) rest
    exact ⟨by intro p hp; rcases List.mem_cons.mp hp with hp|hp; subst p; rfl; exact all p hp, last⟩

end WellNestedWordProblem.ThreeTree

import KSPositions
import Std

namespace TreeAdjoiningLanguages.ScaledWitness

open TreeAdjoiningLanguages.KSObstruction

inductive Dir where | east | north | west | south deriving DecidableEq
abbrev Step := Dir × Option Letter

def dx : Dir → Int | .east => 1 | .west => -1 | _ => 0
def dy : Dir → Int | .north => 1 | .south => -1 | _ => 0
def cx : Letter → Int | .a => 1 | .b => 0 | .c => -1
def cy : Letter → Int | .a => 0 | .b => 1 | .c => -1

def total {A : Type} (f : A → Int) : List A → Int
  | [] => 0
  | a :: as => f a + total f as

@[simp] theorem total_append {A : Type} (f : A → Int) (a b : List A) :
    total f (a ++ b) = total f a + total f b := by
  induction a with
  | nil => simp [total]
  | cons x xs ih => simp [total, ih, Int.add_assoc]

@[simp] theorem total_replicate {A : Type} (f : A → Int) (n : Nat) (a : A) :
    total f (List.replicate n a) = (n : Int) * f a := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp [List.replicate_succ, total, ih, Int.add_mul, Int.add_comm]

/-- Multipliers are x+1 and y+1. The tag moves at the end of a/b or start of c. -/
def cell (x y : Nat) : Letter → List Step
  | .a => List.replicate x (.east, none) ++ [(.east, some .a)]
  | .b => List.replicate y (.north, none) ++ [(.north, some .b)]
  | .c => (.west, some .c) :: List.replicate x (.west, none) ++
                  List.replicate (y+1) (.south, none)

def refine (x y : Nat) (w : List Letter) := w.flatMap (cell x y)

def tags (xs : List Step) := xs.filterMap Prod.snd

@[simp] theorem cell_tag (x y : Nat) (symbol : Letter) : tags (cell x y symbol) = [symbol] := by
  cases symbol <;> simp [tags, cell]

theorem tags_refine (x y : Nat) (w : List Letter) : tags (refine x y w) = w := by
  induction w with
  | nil => rfl
  | cons symbol w ih =>
    change tags (cell x y symbol ++ refine x y w) = symbol :: w
    simpa only [tags, List.filterMap_append] using
      (show tags (cell x y symbol) ++ tags (refine x y w) = symbol :: w by simp [ih])

def errorX (x : Nat) (s : Step) :=
  dx s.1 - ((x : Int)+1) * (s.2.map cx).getD 0
def errorY (y : Nat) (s : Step) :=
  dy s.1 - ((y : Int)+1) * (s.2.map cy).getD 0

theorem whole_error (x y : Nat) (symbol : Letter) :
    total (errorX x) (cell x y symbol) = 0 ∧ total (errorY y) (cell x y symbol) = 0 := by
  cases symbol <;> simp [cell, total, errorX, errorY, dx, dy, cx, cy] <;> omega

theorem partial_error (x y : Nat) (symbol : Letter) (n : Nat) :
    let xs := (cell x y symbol).take n
    0 ≤ total (errorX x) xs ∧ total (errorX x) xs ≤ (x:Int)+1 ∧
    0 ≤ total (errorY y) xs ∧ total (errorY y) xs ≤ (y:Int)+1 := by
  dsimp only
  cases symbol with
  | a =>
    by_cases short : n ≤ x
    · simp [cell, List.take_append, List.take_replicate, Nat.sub_eq_zero_of_le short,
        Nat.min_eq_left short, errorX, errorY, dx, dy]
      omega
    · have long : (cell x y .a).length ≤ n := by simp [cell]; omega
      rw [List.take_of_length_le long, (whole_error x y .a).1, (whole_error x y .a).2]
      omega
  | b =>
    by_cases short : n ≤ y
    · simp [cell, List.take_append, List.take_replicate, Nat.sub_eq_zero_of_le short,
        Nat.min_eq_left short, errorX, errorY, dx, dy]
      omega
    · have long : (cell x y .b).length ≤ n := by simp [cell]; omega
      rw [List.take_of_length_le long, (whole_error x y .b).1, (whole_error x y .b).2]
      omega
  | c =>
    cases n with
    | zero => simp [total]; omega
    | succ n =>
      simp [cell, List.take_append, List.take_replicate, total, errorX, errorY,
        dx, dy, cx, cy, Int.mul_neg] <;> omega

theorem prefix_error (x y : Nat) (w : List Letter) (n : Nat) :
    let xs := (refine x y w).take n
    0 ≤ total (errorX x) xs ∧ total (errorX x) xs ≤ (x:Int)+1 ∧
    0 ≤ total (errorY y) xs ∧ total (errorY y) xs ≤ (y:Int)+1 := by
  induction w generalizing n with
  | nil => simp [refine, total]; omega
  | cons symbol w ih =>
    simp only [refine, List.flatMap_cons]
    change (let xs := (cell x y symbol ++ refine x y w).take n;
      0 ≤ total (errorX x) xs ∧ total (errorX x) xs ≤ (x:Int)+1 ∧
      0 ≤ total (errorY y) xs ∧ total (errorY y) xs ≤ (y:Int)+1)
    by_cases short : n ≤ (cell x y symbol).length
    · simpa only [List.take_append_of_le_length short] using partial_error x y symbol n
    · rw [List.take_append, List.take_of_length_le (Nat.le_of_not_ge short)]
      simpa only [total_append, (whole_error x y symbol).1, (whole_error x y symbol).2, Int.zero_add]
        using ih (n - (cell x y symbol).length)


def cut (x y : Nat) (n : Nat) := (tags ((refine x y word).take n)).length
def fine (x y n : Nat) : Int × Int :=
  let xs := (refine x y word).take n
  (total (fun s => dx s.1) xs, total (fun s => dy s.1) xs)

theorem tags_prefix (x y n : Nat) :
    tags ((refine x y word).take n) = word.take (cut x y n) := by
  let xs := refine x y word
  have join : tags (xs.take n) ++ tags (xs.drop n) = word := by
    rw [← tags_refine x y word]
    change (xs.take n).filterMap Prod.snd ++ (xs.drop n).filterMap Prod.snd = xs.filterMap Prod.snd
    rw [← List.filterMap_append, List.take_append_drop]
  exact (List.take_left (l₁ := tags (xs.take n)) (l₂ := tags (xs.drop n))).symm.trans
    (congrArg (List.take (cut x y n)) join)

theorem cut_first (x y : Nat) : cut x y 0 = 0 := rfl
theorem cut_last (x y : Nat) : cut x y (refine x y word).length = 87 := by
  simp [cut, tags_refine, word_length]

theorem cut_step (x y n : Nat) :
    cut x y n ≤ cut x y (n+1) ∧ cut x y (n+1) ≤ cut x y n + 1 := by
  simp only [cut, List.take_add_one, tags, List.filterMap_append, List.length_append]
  have cap := List.length_filterMap_le Prod.snd (((refine x y word)[n]?).toList)
  have opt : ((refine x y word)[n]?).toList.length ≤ 1 := by
    cases (refine x y word)[n]? <;> simp
  omega

theorem cut_mono (x y : Nat) {n m : Nat} (ord : n ≤ m) : cut x y n ≤ cut x y m := by
  induction ord with
  | refl => exact Nat.le_refl _
  | step h ih => exact Nat.le_trans ih (cut_step x y _).1

def UnitAdjacent (p q : Int × Int) : Prop :=
  (q.1 = p.1+1 ∧ q.2 = p.2) ∨ (q.1 = p.1-1 ∧ q.2 = p.2) ∨
  (q.1 = p.1 ∧ q.2 = p.2+1) ∨ (q.1 = p.1 ∧ q.2 = p.2-1)

theorem unit_step (x y n : Nat) (h : n < (refine x y word).length) :
    UnitAdjacent (fine x y n) (fine x y (n+1)) := by
  simp only [fine, List.take_succ_eq_append_getElem h, total_append, total, Int.add_zero,
    UnitAdjacent]
  cases (refine x y word)[n].1 <;> simp [dx, dy] <;> omega

theorem correction {S : Type} (f : Step → Int) (g : S → Int) (tag : Step → Option S)
    (scale : Int) (xs : List Step) :
    total (fun s => f s - scale * ((tag s).map g).getD 0) xs =
      total f xs - scale * total g (xs.filterMap tag) := by
  induction xs with
  | nil => simp [total]
  | cons s xs ih =>
    cases h : tag s <;> simp [total, h, ih, Int.mul_add] <;> omega

@[simp] private theorem test_a_a : (Letter.a == Letter.a) = true := rfl
@[simp] private theorem test_a_b : (Letter.a == Letter.b) = false := rfl
@[simp] private theorem test_a_c : (Letter.a == Letter.c) = false := rfl
@[simp] private theorem test_b_a : (Letter.b == Letter.a) = false := rfl
@[simp] private theorem test_b_b : (Letter.b == Letter.b) = true := rfl
@[simp] private theorem test_b_c : (Letter.b == Letter.c) = false := rfl
@[simp] private theorem test_c_a : (Letter.c == Letter.a) = false := rfl
@[simp] private theorem test_c_b : (Letter.c == Letter.b) = false := rfl
@[simp] private theorem test_c_c : (Letter.c == Letter.c) = true := rfl

theorem count_x (w : List Letter) : total cx w = (w.count .a : Int) - (w.count .c : Int) := by
  induction w with
  | nil => rfl
  | cons symbol w ih => cases symbol <;> simp [total, cx, ih] <;> omega

theorem count_y (w : List Letter) : total cy w = (w.count .b : Int) - (w.count .c : Int) := by
  induction w with
  | nil => rfl
  | cons symbol w ih => cases symbol <;> simp [total, cy, ih] <;> omega

def coarseX (n : Nat) : Int := (atCut n).a - (atCut n).c
def coarseY (n : Nat) : Int := (atCut n).b - (atCut n).c

theorem rounded_offset (x y n : Nat) :
    let p := fine x y n
    let t := cut x y n
    0 ≤ p.1 - ((x:Int)+1) * coarseX t ∧ p.1 - ((x:Int)+1) * coarseX t ≤ (x:Int)+1 ∧
    0 ≤ p.2 - ((y:Int)+1) * coarseY t ∧ p.2 - ((y:Int)+1) * coarseY t ≤ (y:Int)+1 := by
  let xs := (refine x y word).take n
  have hx : total (errorX x) xs = (fine x y n).1 - ((x:Int)+1)*coarseX (cut x y n) := by
    rw [show total (errorX x) xs = _ from
      correction (fun s => dx s.1) cx Prod.snd ((x:Int)+1) xs]
    change _ - _ * total cx (tags ((refine x y word).take n)) = _
    rw [tags_prefix, count_x]; rfl
  have hy : total (errorY y) xs = (fine x y n).2 - ((y:Int)+1)*coarseY (cut x y n) := by
    rw [show total (errorY y) xs = _ from
      correction (fun s => dy s.1) cy Prod.snd ((y:Int)+1) xs]
    change _ - _ * total cy (tags ((refine x y word).take n)) = _
    rw [tags_prefix, count_y]; rfl
  have h := prefix_error x y word n
  change 0 ≤ total (errorX x) xs ∧ _ at h
  rw [hx, hy] at h
  exact h

theorem all_error_zero (x y : Nat) (w : List Letter) :
    total (errorX x) (refine x y w) = 0 ∧ total (errorY y) (refine x y w) = 0 := by
  induction w with
  | nil => exact ⟨rfl, rfl⟩
  | cons letter w ih =>
    simp only [refine, List.flatMap_cons, total_append] at ih ⊢
    rw [(whole_error x y letter).1, (whole_error x y letter).2, ih.1, ih.2]
    decide

theorem fine_closed (x y : Nat) : fine x y (refine x y word).length = fine x y 0 := by
  have zeros := all_error_zero x y word
  unfold errorX errorY at zeros
  rw [correction, correction] at zeros
  change _ - _ * total cx (tags (refine x y word)) = 0 ∧
    _ - _ * total cy (tags (refine x y word)) = 0 at zeros
  rw [tags_refine] at zeros
  have sx : total cx word = 0 := by decide +kernel
  have sy : total cy word = 0 := by decide +kernel
  simp only [sx, sy, Int.mul_zero, Int.sub_zero] at zeros
  simp [fine, total, zeros.1, zeros.2]

end TreeAdjoiningLanguages.ScaledWitness


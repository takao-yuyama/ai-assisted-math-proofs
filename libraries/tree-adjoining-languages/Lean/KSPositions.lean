import Std

/-!
A cut position of the 87-letter Kanazawa–Salvati word, with the three
prefix counts. Adjacent segments share endpoints.
-/
namespace TreeAdjoiningLanguages.KSObstruction

structure Position where
  idx : Int
  a : Int
  b : Int
  c : Int

def Located (p : Position) : Prop :=
  (0 ≤ p.idx ∧ p.idx ≤ 5 ∧ p.a = p.idx ∧ p.b = 0 ∧ p.c = 0) ∨
  (5 ≤ p.idx ∧ p.idx ≤ 19 ∧ p.a = 5 ∧ p.b = p.idx - 5 ∧ p.c = 0) ∨
  (19 ≤ p.idx ∧ p.idx ≤ 38 ∧ p.a = p.idx - 14 ∧ p.b = 14 ∧ p.c = 0) ∨
  (38 ≤ p.idx ∧ p.idx ≤ 67 ∧ p.a = 24 ∧ p.b = 14 ∧ p.c = p.idx - 38) ∨
  (67 ≤ p.idx ∧ p.idx ≤ 82 ∧ p.a = 24 ∧ p.b = p.idx - 53 ∧ p.c = 29) ∨
  (82 ≤ p.idx ∧ p.idx ≤ 87 ∧ p.a = p.idx - 58 ∧ p.b = 29 ∧ p.c = 29)

def amount (f : Position → Int) (i j k l : Position) : Int := f j - f i + f l - f k

def Ordered (i j k l : Position) : Prop := i.idx ≤ j.idx ∧ j.idx ≤ k.idx ∧ k.idx ≤ l.idx

def Balanced (i j k l : Position) : Prop :=
  let a := amount Position.a i j k l
  let b := amount Position.b i j k l
  let c := amount Position.c i j k l
  a ≤ c+2 ∧ c ≤ a+2 ∧ b ≤ c+2 ∧ c ≤ b+2

def Leaf (i j k l : Position) : Prop :=
  amount Position.a i j k l = 0 ∨ amount Position.b i j k l = 0 ∨ amount Position.c i j k l = 0

/-- The complement misses a letter, or the first component contains
    the central block from offset 18 through 55 and the second lies past 68. -/
def Blocked (i j k l : Position) : Prop :=
  amount Position.a i j k l = 29 ∨ amount Position.b i j k l = 29 ∨
  amount Position.c i j k l = 29 ∨
  (i.idx ≤ 18 ∧ 55 ≤ j.idx ∧ j.idx ≤ 66 ∧ 68 ≤ k.idx)

structure NodeConditions (i j k l : Position) : Prop where
  first : Located i
  second : Located j
  third : Located k
  fourth : Located l
  ordered : Ordered i j k l
  balanced : Balanced i j k l

/-- Derivation whose labels are ordered substring pairs of the fixed word. -/
inductive Decomp : Position → Position → Position → Position → Prop where
  | leaf {i j k l} : NodeConditions i j k l → Leaf i j k l → Decomp i j k l
  | left {i x y j k l} : NodeConditions i j k l →
      Decomp i x x y → Decomp y j k l → Decomp i j k l
  | right {i j k x y l} : NodeConditions i j k l →
      Decomp i j k x → Decomp x y y l → Decomp i j k l
  | wrap {i h j k q l} : NodeConditions i j k l →
      Decomp i h q l → Decomp h j k q → Decomp i j k l

theorem Decomp.conditions {i j k l : Position} (d : Decomp i j k l) :
    NodeConditions i j k l := by cases d <;> assumption

inductive Letter where | a | b | c deriving DecidableEq, Repr

def word : List Letter :=
  List.replicate 5 .a ++ List.replicate 14 .b ++ List.replicate 19 .a ++
  List.replicate 29 .c ++ List.replicate 15 .b ++ List.replicate 5 .a

def atCut (n : Nat) : Position :=
  let w := word.take n
  ⟨n, w.count .a, w.count .b, w.count .c⟩

theorem word_length : word.length = 87 := by decide

theorem cuts_located : ∀ n : Fin 88, Located (atCut n.val) := by
  -- Reduction is over the 88 boundary positions, with three ordinary prefix counts.
  unfold Located
  decide +kernel

end TreeAdjoiningLanguages.KSObstruction

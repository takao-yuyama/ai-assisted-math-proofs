import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Basic
import Mathlib.Data.Set.Basic

/-! The tree language and the error language use the same uniquely decodable blocks. -/
namespace Mcflwn

inductive Letter
  | o | c | a | b | e | sep
  deriving DecidableEq

open Letter

instance : Fintype Letter where
  elems := {o, c, a, b, e, sep}
  complete x := by cases x <;> simp

abbrev Word := List Letter

inductive Block
  | opening (n : ℕ)
  | closing (n : ℕ)
  | leaf
  deriving DecidableEq

open Block

def run (n : ℕ) := List.replicate n a

def code : Block → Word
  | opening n => o :: run n ++ [b]
  | closing n => c :: run n ++ [b]
  | leaf => [e]

def encode (xs : List Block) : Word := xs.flatMap code

@[simp] theorem encode_append (xs ys : List Block) :
    encode (xs ++ ys) = encode xs ++ encode ys := List.flatMap_append

@[simp] theorem encode_cons (x : Block) (xs : List Block) :
    encode (x :: xs) = code x ++ encode xs := rfl

@[simp] theorem encode_nil : encode [] = [] := rfl

private theorem run_cancel {i j : ℕ} {u v : Word}
    (h : run i ++ b :: u = run j ++ b :: v) : i = j ∧ u = v := by
  induction i generalizing j with
  | zero => cases j <;> simp_all [run, List.replicate_succ]
  | succ i ih =>
    cases j with
    | zero => simp [run, List.replicate_succ] at h
    | succ j =>
      simp only [run, List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨rfl, rfl⟩ := ih h
      exact ⟨rfl, rfl⟩

theorem code_cancel {x y : Block} {u v : Word}
    (h : code x ++ u = code y ++ v) : x = y ∧ u = v := by
  cases x <;> cases y <;> simp [code] at h
  · exact ⟨congrArg opening (run_cancel h).1, (run_cancel h).2⟩
  · exact ⟨congrArg closing (run_cancel h).1, (run_cancel h).2⟩
  · exact ⟨rfl, h⟩

theorem encode_injective : Function.Injective encode := by
  intro xs ys h
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => rfl
    | cons y ys => cases y <;> simp [code] at h
  | cons x xs ih =>
    cases ys with
    | nil => cases x <;> simp [code] at h
    | cons y ys =>
      obtain ⟨rfl, h'⟩ := code_cancel h
      exact congrArg (x :: ·) (ih h')

@[simp] theorem sep_notMem_encode (xs : List Block) : sep ∉ encode xs := by
  induction xs with
  | nil => simp
  | cons x xs ih => cases x <;> simp [code, run, ih]

def Agree : Block → Block → Prop
  | opening i, opening j => i = j + 1
  | opening i, leaf => i = 1
  | closing j, closing i => i = j + 1
  | leaf, closing i => i = 1
  | _, _ => True

inductive Tree : List Block → Prop
  | leaf : Tree [Block.leaf]
  | node (i : ℕ) {u v} : Tree u → Tree v →
      Tree ([opening i] ++ u ++ v ++ [closing i])

def perfect : ℕ → List Block
  | 0 => [leaf]
  | n + 1 => [opening (n+1)] ++ perfect n ++ perfect n ++ [closing (n+1)]

def perfectWord (n : ℕ) : Word := encode (perfect n)

theorem perfectWord_succ (n : ℕ) :
    perfectWord (n+1) = code (opening (n+1)) ++ perfectWord n ++ perfectWord n ++ code (closing (n+1)) := by
  simp [perfectWord, perfect]

@[simp] theorem head?_perfect (n : ℕ) :
    (perfect n).head? = some (if n = 0 then leaf else opening n) := by
  cases n <;> simp [perfect]

@[simp] theorem getLast?_perfect (n : ℕ) :
    (perfect n).getLast? = some (if n = 0 then leaf else closing n) := by
  cases n <;> simp only [perfect, List.getLast?_append, List.getLast?_singleton] <;> simp

theorem tree_perfect (n : ℕ) : Tree (perfect n) := by
  induction n with
  | zero => exact .leaf
  | succ n ih => exact .node _ ih ih

theorem isChain_perfect (n : ℕ) : (perfect n).IsChain Agree := by
  induction n with
  | zero => simp [perfect]
  | succ n ih =>
    rw [perfect, List.isChain_append, List.isChain_append, List.isChain_append]
    refine ⟨⟨⟨by simp, ih, ?_⟩, ih, ?_⟩, by simp, ?_⟩
    · cases n <;> simp [Agree]
    · cases n <;> simp only [List.getLast?_append, getLast?_perfect, head?_perfect] <;> simp [Agree]
    · cases n <;> simp only [List.getLast?_append, getLast?_perfect] <;> simp [Agree]

theorem Tree.isChain_iff {xs : List Block} (h : Tree xs) :
    xs.IsChain Agree ↔ ∃ n, xs = perfect n := by
  refine ⟨?_, by rintro ⟨n, rfl⟩; exact isChain_perfect n⟩
  induction h with
  | leaf => exact fun _ => ⟨0, rfl⟩
  | @node i u v _ _ hu hv =>
    intro hc
    simp only [List.isChain_append] at hc
    obtain ⟨j, rfl⟩ := hu hc.1.1.2.1
    obtain ⟨k, rfl⟩ := hv hc.1.2.1
    have hj := hc.1.1.2.2
    have hk := hc.2.2
    have h₁ : i = j+1 := by cases j <;> simpa [Agree] using hj
    have h₂ : i = k+1 := by
      rw [List.getLast?_append, getLast?_perfect] at hk
      cases k <;> simpa [Agree] using hk
    subst i
    have : k = j := by omega
    subst k
    exact ⟨j+1, rfl⟩

def treeLanguage : Set Word := {w | ∃ xs, Tree xs ∧ encode xs = w}

def errorLanguage : Set Word := {w | ∃ xs, ¬ xs.IsChain Agree ∧ encode xs = w}

def perfectLanguage : Set Word := Set.range perfectWord

def baseLanguage : Set Word := treeLanguage ∪ errorLanguage

def double (w : Word) : Word := w ++ [sep] ++ w

def copyLanguage : Set Word := double '' baseLanguage

theorem treeLanguage_sdiff_errorLanguage : treeLanguage \ errorLanguage = perfectLanguage := by
  ext w
  constructor
  · rintro ⟨⟨xs, ht, rfl⟩, hj⟩
    obtain ⟨n, rfl⟩ := ht.isChain_iff.mp (by
      by_contra h
      exact hj ⟨xs, h, rfl⟩)
    exact ⟨n, rfl⟩
  · rintro ⟨n, rfl⟩
    refine ⟨⟨_, tree_perfect n, rfl⟩, ?_⟩
    rintro ⟨ys, hy, he⟩
    exact hy (encode_injective he ▸ isChain_perfect n)

theorem baseLanguage_eq_perfectLanguage_union_errorLanguage : baseLanguage = perfectLanguage ∪ errorLanguage := by
  rw [← treeLanguage_sdiff_errorLanguage]
  ext
  simp [baseLanguage]

theorem exists_encode_eq_of_mem_baseLanguage {w : Word} (hw : w ∈ baseLanguage) : ∃ xs, encode xs = w := by
  rcases hw with ⟨xs, _, rfl⟩ | ⟨xs, _, rfl⟩ <;> exact ⟨xs, rfl⟩

theorem sep_notMem_of_mem_baseLanguage {w : Word} (hw : w ∈ baseLanguage) : sep ∉ w := by
  obtain ⟨xs, rfl⟩ := exists_encode_eq_of_mem_baseLanguage hw
  exact sep_notMem_encode xs

def leaves (w : Word) : ℕ := w.count e

@[simp] theorem leaves_append (u v : Word) : leaves (u ++ v) = leaves u + leaves v :=
  List.count_append

@[simp] theorem leaves_perfectWord (n : ℕ) : leaves (perfectWord n) = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [perfectWord_succ, Nat.pow_succ]
    simp only [leaves_append, ih]
    simp [leaves, code, run, Nat.mul_two, List.count_replicate]

end Mcflwn

import Std

/-! Noncommutative bit comparisons in two mutually centralizing factors. -/

namespace MullerSchupp.GroupComparisons

class GroupLaw (G : Type) where
  one : G
  mul : G → G → G
  inv : G → G
  assoc (a b c : G) : mul (mul a b) c = mul a (mul b c)
  one_mul (a : G) : mul one a = a
  mul_one (a : G) : mul a one = a
  inv_mul (a : G) : mul (inv a) a = one
  mul_inv (a : G) : mul a (inv a) = one

variable {G : Type} [GroupLaw G]
local infixl:70 " ⋆ " => GroupLaw.mul
local notation "𝟙" => GroupLaw.one
local prefix:max "ι" => GroupLaw.inv

attribute [simp] GroupLaw.one_mul GroupLaw.mul_one GroupLaw.inv_mul GroupLaw.mul_inv

private theorem cancel_left (a b : G) : ι a ⋆ (a ⋆ b) = b := by
  rw [← GroupLaw.assoc, GroupLaw.inv_mul, GroupLaw.one_mul]

private theorem cancel_left' (a b : G) : a ⋆ (ι a ⋆ b) = b := by
  rw [← GroupLaw.assoc, GroupLaw.mul_inv, GroupLaw.one_mul]

private theorem inverse_unique {a b : G} (h : a ⋆ b = 𝟙) : b = ι a := by
  calc b = ι a ⋆ (a ⋆ b) := (cancel_left a b).symm
       _ = ι a := by simp [h]

private theorem inv_prod (a b : G) : ι (a ⋆ b) = ι b ⋆ ι a := by
  apply Eq.symm
  apply inverse_unique
  simp [GroupLaw.assoc, cancel_left']

private theorem inv_inv (a : G) : ι (ι a) = a :=
  (inverse_unique (GroupLaw.inv_mul a)).symm

private theorem inv_one : ι (𝟙 : G) = 𝟙 :=
  (inverse_unique (GroupLaw.one_mul (𝟙 : G))).symm

def difference (p q : G) : G := p ⋆ ι q

private theorem translated_difference (p q x : G) :
    difference (p ⋆ x) (q ⋆ x) = difference p q := by
  simp [difference, inv_prod, GroupLaw.assoc, cancel_left']

/-! A cross difference of two distinct copies, P and P x, can only be in D
when x has the form p⁻¹ d q or p⁻¹ d⁻¹ q. -/

def forbidden (values bad : List G) : List G :=
  values.flatMap fun p => (bad ++ bad.map GroupLaw.inv).flatMap fun d =>
    values.map fun q => ι p ⋆ d ⋆ q

private theorem forbidden_mem {values bad : List G} {p d q : G}
    (hp : p ∈ values) (hd : d ∈ bad ++ bad.map GroupLaw.inv) (hq : q ∈ values) :
    ι p ⋆ d ⋆ q ∈ forbidden values bad := by
  exact List.mem_flatMap.mpr ⟨p, hp, List.mem_flatMap.mpr ⟨d, hd, List.mem_map.mpr ⟨q, hq, rfl⟩⟩⟩

private theorem extend_right {values bad : List G} {p q x : G}
    (hp : p ∈ values) (hq : q ∈ values) (hx : x ∉ forbidden values bad) :
    difference (p ⋆ x) q ∉ bad ∧ difference p (q ⋆ x) ∉ bad := by
  constructor
  · intro h
    have mem := forbidden_mem hp (List.mem_append_left _ h) hq
    exact hx (by simpa [difference, GroupLaw.assoc, cancel_left] using mem)
  · intro h
    have hd : ι (difference p (q ⋆ x)) ∈ bad.map GroupLaw.inv := List.mem_map.mpr
      ⟨difference p (q ⋆ x), h, rfl⟩
    have mem := forbidden_mem hq (List.mem_append_right _ hd) hp
    exact hx (by simpa [difference, inv_prod, inv_inv, GroupLaw.assoc, cancel_left] using mem)

def appendBit {I : Type} (f : I → G) (x : G) : I × Bool → G
  | (i, false) => f i
  | (i, true) => f i ⋆ x

def Separated {I : Type} (f : I → G) (bad : List G) : Prop :=
  ∀ i j, i ≠ j → difference (f i) (f j) ∉ bad

theorem extend_separated {I : Type} (f : I → G) (values bad : List G) (x : G)
    (covered : ∀ i, f i ∈ values) (old : Separated f bad)
    (fresh : x ∉ forbidden values bad) : Separated (appendBit f x) bad := by
  rintro ⟨i, bi⟩ ⟨j, bj⟩ h
  cases bi <;> cases bj
  · exact old i j (fun e => h (by simp [e]))
  · exact (extend_right (covered i) (covered j) fresh).2
  · exact (extend_right (covered i) (covered j) fresh).1
  · simp only [appendBit, translated_difference]
    exact old i j (fun e => h (by simp [e]))

private theorem flatMap_length_constant {A B : Type} (xs : List A) (f : A → List B)
    (n : Nat) (h : ∀ a, (f a).length = n) : (xs.flatMap f).length = xs.length * n := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih, h, Nat.succ_mul, Nat.add_comm]

theorem forbidden_length (values bad : List G) :
    (forbidden values bad).length = values.length * (bad.length * 2) * values.length := by
  unfold forbidden
  rw [flatMap_length_constant _ _ ((bad.length * 2) * values.length)]
  · simp [Nat.mul_assoc]
  · intro p
    rw [flatMap_length_constant _ _ values.length]
    · simp [Nat.mul_two]
    · intro d
      simp

theorem greedy_step (pool values bad : List G) (distinct : pool.Nodup)
    (room : values.length * (bad.length * 2) * values.length < pool.length) :
    ∃ x ∈ pool, x ∉ forbidden values bad := by
  classical
  apply Classical.byContradiction
  intro none
  have h := distinct.length_le_of_subset (l₂ := forbidden values bad) (fun x hx => by
    apply Classical.byContradiction
    intro missing
    exact none ⟨_, hx, missing⟩)
  rw [forbidden_length] at h
  omega

/-! Each new bit appends the same group element on the right for value one. -/

def Bits : Nat → Type
  | 0 => Unit
  | n + 1 => Bits n × Bool

inductive OrderedCode (pool : List G) : (n : Nat) → (Bits n → G) → Prop where
  | zero : OrderedCode pool 0 (fun _ => 𝟙)
  | next {n : Nat} {f : Bits n → G} (old : OrderedCode pool n f) (x : G)
      (chosen : x ∈ pool) : OrderedCode pool (n + 1) (appendBit f x)

theorem ordered_code_exists (pool bad : List G) (distinct : pool.Nodup) (m : Nat)
    (room : ∀ k < m, 2 ^ k * (bad.length * 2) * 2 ^ k < pool.length) :
    ∃ (f : Bits m → G) (values : List G), OrderedCode pool m f ∧ Separated f bad ∧
      values.length = 2 ^ m ∧ ∀ i, f i ∈ values := by
  induction m with
  | zero =>
    refine ⟨fun _ => 𝟙, [𝟙], .zero, ?_, by simp, by simp⟩
    intro i j ne
    apply False.elim
    apply ne
    cases i
    cases j
    rfl
  | succ n ih =>
    obtain ⟨f, values, code, sep, len, covered⟩ :=
      ih (fun k hk => room k (by omega))
    obtain ⟨x, chosen, fresh⟩ := greedy_step pool values bad distinct
      (by rw [len]; exact room n (by omega))
    refine ⟨appendBit f x, values ++ values.map (fun p => p ⋆ x), .next code x chosen,
      extend_separated f values bad x covered sep fresh, ?_, ?_⟩
    · simp [len, Nat.pow_succ, Nat.mul_two]
    · rintro ⟨i, b⟩
      cases b
      · exact List.mem_append_left _ (covered i)
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨f i, covered i, rfl⟩)

/-! The newest comparison is stored at the front. Earlier differences are
multiplied on the left, in their actual chronological order. -/

def comparisonProduct : List (G × G) → G
  | [] => 𝟙
  | (p, q) :: earlier => comparisonProduct earlier ⋆ difference p q

/-- All possible products in one lane, with independently chosen operands at
every earlier comparison. Keeping repetitions gives a simple cardinal bound. -/
def histories : List (List G) → List G
  | [] => [𝟙]
  | values :: earlier =>
    (histories earlier).flatMap fun u =>
      values.flatMap fun p => values.map fun q => u ⋆ difference p q

theorem history_size (values : List G) (earlier : List (List G)) :
    (histories (values :: earlier)).length =
      (histories earlier).length * (values.length * values.length) := by
  rw [histories]
  apply flatMap_length_constant
  intro u
  apply flatMap_length_constant
  intro p
  simp

inductive Possible : List (G × G) → List (List G) → Prop where
  | nil : Possible [] []
  | cons {p q : G} {values : List G} {pairs : List (G × G)} {pools : List (List G)}
      (hp : p ∈ values) (hq : q ∈ values) (old : Possible pairs pools) :
      Possible ((p, q) :: pairs) (values :: pools)

theorem product_in_histories {pairs : List (G × G)} {pools : List (List G)}
    (tracked : Possible pairs pools) : comparisonProduct pairs ∈ histories pools := by
  induction tracked with
  | nil => simp [comparisonProduct, histories]
  | cons hp hq _ ih =>
    exact List.mem_flatMap.mpr ⟨_, ih, List.mem_flatMap.mpr ⟨_, hp,
      List.mem_map.mpr ⟨_, hq, rfl⟩⟩⟩

theorem newest_comparison {I : Type} {f : I → G} {bad : List G}
    (sep : Separated f bad) (i j : I) (previous : G) (history : ι previous ∈ bad) :
    previous ⋆ difference (f i) (f j) = 𝟙 ↔ previous = 𝟙 ∧ i = j := by
  constructor
  · intro trivial
    have equal : i = j := by
      apply Classical.byContradiction
      intro ne
      exact sep i j ne ((inverse_unique trivial) ▸ history)
    subst j
    exact ⟨by simpa [difference] using trivial, rfl⟩
  · rintro ⟨rfl, rfl⟩
    simp [difference]

/-- The lists of functions and pairs are newest first. Each pair of bit rows
may be chosen independently; adjacent comparisons may reuse a row. -/
inductive Run {I : Type} : List (I → G) → List (I × I) → List (G × G) → Prop where
  | nil : Run [] [] []
  | cons {fs : List (I → G)} {rows : List (I × I)} {pairs : List (G × G)}
      (f : I → G) (i j : I) (prior : Run fs rows pairs) :
      Run (f :: fs) ((i, j) :: rows) ((f i, f j) :: pairs)

theorem lane_codes_exist (pool : List G) (distinct : pool.Nodup) (m r : Nat)
    (room : ∀ j < r, ∀ k < m,
      2 ^ k * ((2 ^ m * 2 ^ m) ^ j * 2) * 2 ^ k < pool.length) :
    ∃ (codes : List (Bits m → G)) (ranges : List (List G)),
      codes.length = r ∧ (∀ f ∈ codes, OrderedCode pool m f) ∧
      (histories ranges).length = (2 ^ m * 2 ^ m) ^ r ∧
      ∀ rows pairs, Run codes rows pairs → Possible pairs ranges ∧
        (comparisonProduct pairs = 𝟙 ↔ ∀ row ∈ rows, row.1 = row.2) := by
  induction r with
  | zero =>
    refine ⟨[], [], rfl, by simp, by simp [histories], ?_⟩
    intro rows pairs run
    cases run
    exact ⟨.nil, by simp [comparisonProduct]⟩
  | succ t ih =>
    obtain ⟨prior, ranges, len, ordered, size, correct⟩ :=
      ih (fun j hj => room j (by omega))
    let bad := (histories ranges).map GroupLaw.inv
    obtain ⟨f, values, code, sep, valueCount, covered⟩ :=
      ordered_code_exists pool bad distinct m (by
        intro k hk
        simpa [bad, size] using room t (by omega) k hk)
    refine ⟨f :: prior, values :: ranges, by simp [len], ?_, ?_, ?_⟩
    · intro g member
      rcases List.mem_cons.mp member with eq | prev
      · exact eq ▸ code
      · exact ordered g prev
    · rw [history_size, size, valueCount, Nat.pow_succ]
    · intro rows pairs run
      cases run with
      | cons _ i j earlier =>
        obtain ⟨tracked, accepted⟩ := correct _ _ earlier
        refine ⟨.cons (covered i) (covered j) tracked, ?_⟩
        rw [comparisonProduct, newest_comparison sep i j _ (by
          exact List.mem_map.mpr ⟨_, product_in_histories tracked, rfl⟩), accepted]
        simp [and_comm]

/-- One common pool bound suffices at all steps in all comparisons. -/
theorem uniform_room (m r j k : Nat) (hj : j < r) (hk : k < m) :
    2 ^ k * ((2 ^ m * 2 ^ m) ^ j * 2) * 2 ^ k ≤ 2 ^ (2 * m * r - 1) := by
  have size : 2 ^ k * ((2 ^ m * 2 ^ m) ^ j * 2) * 2 ^ k =
      2 ^ (k + ((m + m) * j + 1) + k) := by
    simp only [Nat.pow_add, Nat.pow_mul, Nat.pow_one]
  rw [size]
  apply Nat.pow_le_pow_right (by decide)
  have upper := Nat.mul_le_mul_left (m + m) hj
  change (m + m) * (j + 1) ≤ (m + m) * r at upper
  rw [Nat.mul_succ] at upper
  rw [Nat.two_mul]
  omega

/-! Evaluation before taking a quotient. The following factorization only
requires elements of the two different lanes to commute. -/

def wordProduct : List G → G
  | [] => 𝟙
  | a :: w => a ⋆ wordProduct w

private theorem product_append (a b : List G) :
    wordProduct (a ++ b) = wordProduct a ⋆ wordProduct b := by
  induction a with
  | nil => simp [wordProduct]
  | cons x xs ih => simp [wordProduct, ih, GroupLaw.assoc]

theorem inverse_reading (w : List G) :
    wordProduct (w.reverse.map GroupLaw.inv) = ι (wordProduct w) := by
  induction w with
  | nil => simp [wordProduct, inv_one]
  | cons a w ih =>
    simp only [List.reverse_cons, List.map_append, product_append, ih, List.map_cons, List.map_nil, wordProduct, GroupLaw.mul_one, inv_prod]

private theorem commute_product (k : G) (xs : List G)
    (cross : ∀ h ∈ xs, k ⋆ h = h ⋆ k) : k ⋆ wordProduct xs = wordProduct xs ⋆ k := by
  induction xs with
  | nil => simp [wordProduct]
  | cons h rest ih =>
    have head := cross h (by simp)
    have tail := ih (fun x hx => cross x (List.mem_cons_of_mem _ hx))
    simp only [wordProduct]
    rw [← GroupLaw.assoc, head, GroupLaw.assoc, tail, GroupLaw.assoc]

theorem two_lane_product (cells : List (G × G))
    (cross : ∀ p ∈ cells, ∀ q ∈ cells, p.2 ⋆ q.1 = q.1 ⋆ p.2) :
    wordProduct (cells.map fun p => p.1 ⋆ p.2) =
      wordProduct (cells.map Prod.fst) ⋆ wordProduct (cells.map Prod.snd) := by
  induction cells with
  | nil => simp [wordProduct]
  | cons p rest ih =>
    have tail := ih (fun q hq r hr => cross q (List.mem_cons_of_mem _ hq) r (List.mem_cons_of_mem _ hr))
    have move := commute_product p.2 (rest.map Prod.fst) (by
      intro h member
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp member
      exact cross p (by simp) q (List.mem_cons_of_mem _ hq))
    simp only [List.map_cons, wordProduct, tail]
    rw [GroupLaw.assoc, ← GroupLaw.assoc p.2, move, GroupLaw.assoc, GroupLaw.assoc]

end MullerSchupp.GroupComparisons

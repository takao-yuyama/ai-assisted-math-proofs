import CesaroCFL.Mass

/-! Decompose words at their delimiters, retaining the unfinished suffix separately. -/

namespace CesaroCFL
namespace Blocks

variable {A D : Type*}

abbrev Parts (A D : Type*) := List (List A × D) × List A

def block (p : List A × D) : List (A ⊕ D) := p.1.map Sum.inl ++ [.inr p.2]

def assemble (p : Parts A D) : List (A ⊕ D) :=
  p.1.flatMap block ++ p.2.map Sum.inl

def prepend (a : A) : Parts A D → Parts A D
  | ([], v) => ([], a :: v)
  | ((w, d) :: ps, v) => ((a :: w, d) :: ps, v)

def split : List (A ⊕ D) → Parts A D
  | [] => ([], [])
  | .inr d :: w => (([], d) :: (split w).1, (split w).2)
  | .inl a :: w => prepend a (split w)

@[simp] lemma split_inl (a : A) (w : List (A ⊕ D)) :
    split (.inl a :: w) = prepend a (split w) := rfl

@[simp] lemma split_inr (d : D) (w : List (A ⊕ D)) :
    split (.inr d :: w) = (([], d) :: (split w).1, (split w).2) := rfl

@[simp] lemma split_tail (w : List A) :
    split (D := D) (w.map Sum.inl) = ([], w) := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [ih, prepend]

@[simp] lemma split_block (ps : List (List A × D)) (u v : List A) (d : D)
    {w : List (A ⊕ D)} (h : split w = (ps, v)) :
    split (block (u, d) ++ w) = ((u, d) :: ps, v) := by
  induction u with
  | nil => simp [block, h]
  | cons a u ih =>
    change split (.inl a :: (block (u, d) ++ w)) = _
    rw [split_inl, ih]
    rfl

@[simp] lemma split_assemble (p : Parts A D) : split (assemble p) = p := by
  obtain ⟨ps, v⟩ := p
  induction ps with
  | nil => exact split_tail v
  | cons b ps ih =>
    obtain ⟨u, d⟩ := b
    simpa [assemble, List.append_assoc] using split_block ps u v d ih

@[simp] lemma assemble_split (w : List (A ⊕ D)) : assemble (split w) = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | inr d =>
      simpa [assemble, block] using congrArg (List.cons (.inr d)) ih
    | inl a =>
      generalize he : split w = p at ih ⊢
      rcases p with ⟨_ | ⟨⟨u, d⟩, ps⟩, v⟩ <;>
        simp_all [assemble, prepend, block]

def equiv : List (A ⊕ D) ≃ Parts A D :=
  ⟨split, assemble, assemble_split, split_assemble⟩

open scoped ENNReal

lemma weight_assemble (q : A ⊕ D → ℝ≥0∞) (ps : List (List A × D)) (v : List A) :
    weight q (assemble (ps, v)) =
      weight (fun b => weight q (block b)) ps * weight (q ∘ Sum.inl) v := by
  induction ps with
  | nil => simp [assemble]
  | cons b ps ih =>
    simp only [assemble, List.flatMap_cons, List.append_assoc, weight_append, weight_cons] at *
    rw [weight_map]
    rw [weight_map] at ih
    rw [mul_assoc, ih, ← mul_assoc]

end Blocks

abbrev Red := Bool ⊕ Bool
abbrev Blue := Unit ⊕ Fin 31
abbrev RedBlock := List Bool × Bool
abbrev BlueBlock := List Unit × Fin 31

/-- The content of the j-th red demand block. -/
def demandWord : ℕ → List Bool
  | 0 => [false, true]
  | j + 1 => demandWord j ++ (List.replicate (2 ^ (j + 1)) false ++ [true])

def demandWordLength (j : ℕ) : ℕ := (demandWord j).length

lemma demandWordLength_eq (j : ℕ) : demandWordLength j = 2 ^ (j + 1) + j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [demandWordLength, demandWord, List.length_append, List.length_replicate,
      List.length_cons, List.length_nil] at ih ⊢
    rw [ih, pow_succ (2 : ℕ) (j+1)]
    omega

lemma demandWordLength_strictMono : StrictMono demandWordLength := by
  apply strictMono_nat_of_lt_succ
  intro j
  simp [demandWordLength, demandWord]

lemma demandWord_injective : Function.Injective demandWord := by
  intro i j h
  exact demandWordLength_strictMono.injective (congrArg List.length h)

def IsDemandWord (w : List Bool) : Prop := ∃ j, w = demandWord j

noncomputable def demand (p : List Bool × Bool) : Option ℕ :=
  open Classical in
  if IsDemandWord p.1 then some p.1.length else none

/-- An order-preserving assignment of requests to distinct completed blue blocks. -/
inductive Matches {β : Type*} (capacity : β → ℕ) : List ℕ → List β → Prop
  | done (bs) : Matches capacity [] bs
  | skip {hs bs} (b) : Matches capacity hs bs → Matches capacity hs (b :: bs)
  | take {h hs b bs} : h ≤ capacity b → Matches capacity hs bs →
      Matches capacity (h :: hs) (b :: bs)

namespace Matches

variable {β : Type*} {capacity : β → ℕ}

lemma tail {h : ℕ} {hs : List ℕ} {bs : List β} :
    Matches capacity (h :: hs) bs → Matches capacity hs bs := by
  intro hm
  generalize he : h :: hs = xs at hm
  induction hm generalizing h hs with
  | done => simp at he
  | skip b hm ih => exact .skip b (ih he)
  | take hh hm _ => cases he; exact .skip _ hm

lemma cons_iff {h : ℕ} {hs : List ℕ} {b : β} {bs : List β} :
    Matches capacity (h :: hs) (b :: bs) ↔
      if h ≤ capacity b then Matches capacity hs bs else Matches capacity (h :: hs) bs := by
  by_cases hb : h ≤ capacity b
  · rw [ite_eq_left hb]
    constructor
    · intro hm
      cases hm with
      | skip _ hm => exact hm.tail
      | take _ hm => exact hm
    · exact .take hb
  · rw [ite_eq_right hb]
    constructor
    · intro hm
      cases hm with
      | skip _ hm => exact hm
      | take h _ => exact (hb h).elim
    · exact .skip b

lemma nil_iff {hs : List ℕ} : Matches capacity hs [] ↔ hs = [] := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact .done []

lemma append_right {hs : List ℕ} {bs cs : List β} (h : Matches capacity hs bs) :
    Matches capacity hs (bs ++ cs) := by
  induction h with
  | done => exact .done _
  | skip b _ ih => exact .skip b ih
  | take hh _ ih => exact .take hh ih

lemma snoc {hs : List ℕ} {bs : List β} {h : ℕ}
    (hm : Matches capacity (hs ++ [h]) bs) :
    ∃ pre b post, bs = pre ++ b :: post ∧ h ≤ capacity b ∧ Matches capacity hs pre := by
  generalize he : hs ++ [h] = xs at hm
  induction hm generalizing hs with
  | done => simp at he
  | skip b hm ih =>
    obtain ⟨pre, c, post, rfl, hh, hp⟩ := ih he
    exact ⟨b :: pre, c, post, rfl, hh, .skip b hp⟩
  | @take k ks b bs hk hm ih =>
    cases hs with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at he
      exact ⟨[], b, bs, rfl, he.1 ▸ hk, .done []⟩
    | cons x hs =>
      simp only [List.cons_append, List.cons.injEq] at he
      obtain ⟨pre, c, post, rfl, hh, hp⟩ := ih he.2
      exact ⟨b :: pre, c, post, rfl, hh, .take (he.1 ▸ hk) hp⟩

lemma take_snoc {hs : List ℕ} {bs cs : List β} {b : β} {h : ℕ}
    (hm : Matches capacity hs bs) (hh : h ≤ capacity b) :
    Matches capacity (hs ++ [h]) (bs ++ b :: cs) := by
  induction hm with
  | done es =>
    induction es with
    | nil => exact .take hh (.done _)
    | cons a es ih => exact .skip a ih
  | skip a _ ih => exact .skip a ih
  | take hk _ ih => exact .take hk ih

end Matches

noncomputable def requests (rs : List (List Bool × Bool)) : List ℕ :=
  rs.reverse.filterMap demand

def capacity (p : List Unit × Fin 31) : ℕ := p.1.length

def MatchesWords (x : List Red) (z : List Blue) : Prop :=
  Matches capacity (requests (Blocks.split x).1) (Blocks.split z).1

end CesaroCFL

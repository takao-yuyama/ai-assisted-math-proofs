import CesaroCFL.Grammar

/-! The least-language semantics of a grammar with language-valued terminal symbols. -/

namespace CesaroCFL
namespace Macro

variable {α β N : Type}

def eval (H : α → Language β) (S : N → Language β) : List (Symbol α N) → Language β
  | [] => 1
  | .terminal a :: r => H a * eval H S r
  | .nonterminal A :: r => S A * eval H S r

@[simp] lemma eval_nil (H : α → Language β) (S : N → Language β) :
    eval H S [] = 1 := rfl

@[simp] lemma eval_t (H : α → Language β) (S : N → Language β) (a : α) (r) :
    eval H S (t a :: r) = H a * eval H S r := rfl

@[simp] lemma eval_nt (H : α → Language β) (S : N → Language β) (A : N) (r) :
    eval H S (nt A :: r) = S A * eval H S r := rfl

@[simp] lemma eval_append (H : α → Language β) (S : N → Language β) (r s) :
    eval H S (r ++ s) = eval H S r * eval H S s := by
  induction r with
  | nil => simp
  | cons x r ih => cases x <;> simp [ih, mul_assoc]

lemma eval_word (H : α → Language β) (S : N → Language β) (w : List α) :
    eval H S (w.map t) = substWord H w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [ih]

def generated (G : ContextFreeGrammar α) (H : α → Language β) (A : G.NT) :
    Language β :=
  substitute (generatedFrom G A) H

lemma substitute_mul (P Q : Language α) (H : α → Language β) :
    substitute (P * Q) H = substitute P H * substitute Q H := by
  apply Language.ext
  intro w
  constructor
  · rintro ⟨v, hv, hw⟩
    obtain ⟨p, hp, q, hq, rfl⟩ := Language.mem_mul.mp hv
    rw [substWord_append] at hw
    obtain ⟨u, hu, z, hz, rfl⟩ := Language.mem_mul.mp hw
    exact Language.append_mem_mul (show u ∈ substitute P H from ⟨p, hp, hu⟩)
      (show z ∈ substitute Q H from ⟨q, hq, hz⟩)
  · rintro ⟨u, ⟨p, hp, hu⟩, z, ⟨q, hq, hz⟩, rfl⟩
    exact ⟨p ++ q, Language.append_mem_mul hp hq,
      by simpa only [substWord_append] using Language.append_mem_mul hu hz⟩

lemma eval_generated (G : ContextFreeGrammar α) (H : α → Language β) (r) :
    eval H (generated G H) r = substitute (yields (generatedFrom G) r) H := by
  induction r with
  | nil =>
    change (1 : Language β) = substitute {[]} H
    rw [substitute_singleton, substWord_nil]
  | cons x r ih =>
    cases x <;> simp [substitute_mul, generated, ih]

lemma step (G : ContextFreeGrammar α) (H : α → Language β) {A : G.NT}
    {r : List (Symbol α G.NT)} (hr : (⟨A, r⟩ : ContextFreeRule α G.NT) ∈ G.rules)
    {w : List β} (hw : w ∈ eval H (generated G H) r) : w ∈ generated G H A := by
  rw [eval_generated] at hw
  obtain ⟨v, hv, hvw⟩ := hw
  exact ⟨v, step_of_mem G hr hv, hvw⟩

lemma generated_le (G : ContextFreeGrammar α) (H : α → Language β)
    (S : G.NT → Language β) (hS : ∀ r ∈ G.rules, eval H S r.output ≤ S r.input)
    (A : G.NT) : generated G H A ≤ S A := by
  rintro w ⟨v, hv, hw⟩
  have aux {p q : List (Symbol α G.NT)} (h : G.Derives p q) :
      eval H S q ≤ eval H S p := by
    induction h with
    | refl => exact le_rfl
    | tail _ h ih =>
      refine le_trans ?_ ih
      obtain ⟨r, hr, h⟩ := h
      obtain ⟨p, q, rfl, rfl⟩ := h.exists_parts
      simp only [eval_append, eval_nt, eval_nil, mul_one, mul_assoc]
      rintro _ ⟨x, hx, yz, ⟨y, hy, z, hz, rfl⟩, rfl⟩
      exact Language.append_mem_mul hx (Language.append_mem_mul (hS r hr hy) hz)
  have h := aux (show G.Derives [nt A] (v.map t) from hv)
  rw [eval_word, eval_nt, eval_nil, mul_one] at h
  exact h hw

lemma isContextFree_generated [Fintype α] (G : ContextFreeGrammar α)
    (H : α → Language β) (hH : ∀ a, (H a).IsContextFree) (A : G.NT) :
    (generated G H A).IsContextFree :=
  Language.IsContextFree.substitute
    (⟨{ G with initial := A }, rfl⟩ : (generatedFrom G A).IsContextFree) H hH

end Macro
end CesaroCFL

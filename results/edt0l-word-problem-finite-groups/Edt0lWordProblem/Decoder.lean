import Edt0lWordProblem.Erase
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Changing the alphabet by prefix coding

Each codeword consists of an identifying header, made entirely of identity
words, followed by a representative of the required element. A decoder
remembers an unfinished codeword and rejects nonterminals.
-/

namespace Edt0lWordProblem
open FreeMonoid
universe u

variable {X Y V G : Type u} [Group G]

/-- A decoder on the full derivation alphabet. Returning to the start state
guarantees terminality and preserves the group evaluation. -/
structure Decoder (V : Type u) (e : FreeMonoid X →* G) (f : FreeMonoid Y →* G) where
  Q : Type u
  finite : Finite Q
  start : Q
  run : Q → List (X ⊕ V) → Q × List (Option Y)
  nil : ∀ q, run q [] = (q, [])
  append : ∀ q s t, run q (s ++ t) =
    ((run (run q s).1 t).1, (run q s).2 ++ (run (run q s).1 t).2)
  small : ∀ q a, (erase (run q [a]).2).length ≤ 1
  complete : ∀ w, ∃ v : List X, run start (v.map Sum.inl) = (start, w)
  sound : ∀ v, (run start v).1 = start →
    ∃ s : List X, v = s.map Sum.inl ∧ e (ofList s) = f (ofList (erase (run start v).2))

attribute [instance] Decoder.finite

namespace Decoder

private def tag (a b : List X) : ℕ → List X
  | 0 => b
  | n+1 => a ++ tag a b n

private theorem tag_sep {x y : X} (h : x ≠ y) (a b : List X)
    (n m : ℕ) (v w : List X)
    (e : tag (x::a) (y::b) n ++ v = tag (x::a) (y::b) m ++ w) : n = m := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => rfl
    | succ m => exact (h (List.cons.inj e).1.symm).elim
  | succ n ih =>
    cases m with
    | zero => exact (h (List.cons.inj e).1).elim
    | succ m =>
      simp only [tag, List.append_assoc, List.append_cancel_left_eq] at e
      exact congrArg Nat.succ (ih m e)

private structure Code (e : FreeMonoid X →* G) (f : FreeMonoid Y →* G) where
  word : Option Y → List X
  ne : ∀ z, word z ≠ []
  sep : ∀ z z' r, word z = word z' ++ r → z = z' ∧ r = []
  value : ∀ z, e (ofList (word z)) = f (ofList (erase [z]))

private theorem exists_code [Nontrivial X] [Finite Y] (e : FreeMonoid X →* G)
    (he : Function.Surjective e) (f : FreeMonoid Y →* G) : Nonempty (Code e f) := by
  classical
  let := Fintype.ofFinite (Option Y)
  let i := Fintype.equivFin (Option Y)
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  obtain ⟨u, hu⟩ := he (e (of x))⁻¹
  obtain ⟨v, hv⟩ := he (e (of y))⁻¹
  let t := tag (x :: u.toList) (y :: v.toList)
  choose r hr using fun z : Option Y => he (f (ofList (erase [z])))
  refine ⟨fun z => t (i z).val ++ (r z).toList, ?_, ?_, ?_⟩
  · intro z
    cases (i z).val <;> simp [t, tag]
  · intro z z' w hw
    rw [List.append_assoc] at hw
    have heq := tag_sep hxy u.toList v.toList _ _ _ _ hw
    obtain rfl := i.injective (Fin.ext heq)
    exact ⟨rfl, by simpa using hw.symm⟩
  · intro z
    have ht (n) : e (ofList (t n)) = 1 := by
      induction n with
      | zero => simp [t, tag, hv]
      | succ n ih =>
        change e (ofList ((x :: u.toList) ++ t n)) = 1
        rw [ofList_append, map_mul, ih]
        simp [hu]
    rw [ofList_append, map_mul, ht, one_mul, ofList_toList, hr]

private abbrev State (X : Type u) (b : ℕ) := Option {s : List X // s.length ≤ b}

private def exec {Q A B : Type u} (step : Q → A → Q × List B) :
    Q → List A → Q × List B
  | q, [] => (q, [])
  | q, a :: s =>
    let r := step q a
    let t := exec step r.1 s
    (t.1, r.2 ++ t.2)

private lemma exec_append {Q A B : Type u} (step : Q → A → Q × List B) (q : Q)
    (s t : List A) : exec step q (s ++ t) =
    ((exec step (exec step q s).1 t).1,
      (exec step q s).2 ++ (exec step (exec step q s).1 t).2) := by
  induction s generalizing q with
  | nil => rfl
  | cons a s ih => simp [exec, ih]

private lemma exec_last {Q A B : Type u} (step : Q → A → Q × List B) (q : Q)
    (s : List A) (a : A) : exec step q (s ++ [a]) =
    ((step (exec step q s).1 a).1,
      (exec step q s).2 ++ (step (exec step q s).1 a).2) := by
  rw [exec_append]
  simp [exec]

namespace Code

variable {e : FreeMonoid X →* G} {f : FreeMonoid Y →* G}
  (c : Code e f) (b : ℕ)

private def start : State X b := some ⟨[], Nat.zero_le _⟩

private noncomputable def step : State X b → X ⊕ V → State X b × List (Option Y) := by
  classical
  exact fun
    | some s, .inl x =>
      if h : ∃ z, c.word z = s.val ++ [x] then (start b, [h.choose])
      else if h : (s.val ++ [x]).length ≤ b then (some ⟨s.val ++ [x], h⟩, [])
      else (none, [])
    | _, _ => (none, [])

private lemma prefix_run (bound : ∀ z, (c.word z).length ≤ b)
    (z : Option Y) (s r : List X) (hne : r ≠ []) (hs : c.word z = s ++ r) :
    ∃ h, exec (c.step (V := V) b) (start b) (s.map Sum.inl) = (some ⟨s,h⟩, []) := by
  induction s using List.reverseRecOn generalizing r with
  | nil => exact ⟨Nat.zero_le _, rfl⟩
  | append_singleton s x ih =>
    have hh : (s ++ [x]).length ≤ b := by
      have := bound z
      rw [hs, List.length_append] at this
      omega
    obtain ⟨h, e'⟩ := ih ([x] ++ r) (by simp) (by rw [hs, List.append_assoc])
    have hno : ¬∃ z', c.word z' = s ++ [x] := by
      rintro ⟨z', hz'⟩
      exact hne (c.sep z z' r (by rw [hs, hz'])).2
    refine ⟨hh, ?_⟩
    rw [List.map_append, List.map_singleton, exec_last, e']
    simp only [step, dite_eq_right hno, dite_eq_left hh, List.nil_append]

private lemma word_run (bound : ∀ z, (c.word z).length ≤ b) (z : Option Y) :
    exec (c.step (V := V) b) (start b) ((c.word z).map Sum.inl) = (start b, [z]) := by
  obtain ⟨s, x, hs⟩ : ∃ s x, c.word z = s ++ [x] := by
    have h := c.ne z
    generalize c.word z = w at *
    induction w using List.reverseRecOn with
    | nil => contradiction
    | append_singleton s x _ => exact ⟨s, x, rfl⟩
  obtain ⟨h, hh⟩ := c.prefix_run (V := V) b bound z s [x] (by simp) hs
  have hex : ∃ z', c.word z' = s ++ [x] := ⟨z, hs⟩
  have hz : hex.choose = z := (c.sep _ _ [] (by rw [List.append_nil, hex.choose_spec, hs])).1
  rw [hs, List.map_append, List.map_singleton, exec_last, hh]
  simp [step, hex, hz]

private lemma step_sound (s t : {s : List X // s.length ≤ b}) (a : X ⊕ V)
    (h : (c.step b (some s) a).1 = some t) :
    ∃ x, a = Sum.inl x ∧ e (ofList s.val) * e (of x) =
      f (ofList (erase (c.step b (some s) a).2)) * e (ofList t.val) := by
  cases a with
  | inr v => simp [step] at h
  | inl x =>
    refine ⟨x, rfl, ?_⟩
    simp only [step] at h ⊢
    by_cases hx : ∃ z, c.word z = s.val ++ [x]
    · rw [dite_eq_left hx] at h ⊢
      cases h
      have hc := c.value hx.choose
      rw [hx.choose_spec] at hc
      simpa [start] using hc
    · rw [dite_eq_right hx] at h ⊢
      by_cases hb : (s.val ++ [x]).length ≤ b
      · rw [dite_eq_left hb] at h ⊢
        cases h
        simp
      · rw [dite_eq_right hb] at h
        contradiction

private lemma exec_sound (v : List (X ⊕ V)) (t : {s : List X // s.length ≤ b})
    (h : (exec (c.step b) (start b) v).1 = some t) :
    ∃ s : List X, v = s.map Sum.inl ∧
      e (ofList s) = f (ofList (erase (exec (c.step b) (start b) v).2)) * e (ofList t.val) := by
  induction v using List.reverseRecOn generalizing t with
  | nil =>
    cases h
    exact ⟨[], rfl, by simp [exec]⟩
  | append_singleton v a ih =>
    rw [exec_last] at h ⊢
    cases he : (exec (c.step b) (start b) v).1 with
    | none =>
      rw [he] at h
      cases a <;> simp [step] at h
    | some s =>
      rw [he] at h
      obtain ⟨w, hw, val⟩ := ih s he
      obtain ⟨x, hx, hv⟩ := c.step_sound b s t a h
      refine ⟨w ++ [x], by simp [hw, hx], ?_⟩
      simp only [ofList_append, ofList_cons, ofList_nil, map_mul, mul_one,
        val, erase_append, mul_assoc, hv]

end Code

/-- A finite decoder exists whenever the source alphabet contains two letters
and generates the group as a monoid. -/
theorem nonempty_decoder (V : Type u) [Nontrivial X] [Finite X] [Finite Y]
    (e : FreeMonoid X →* G) (he : Function.Surjective e) (f : FreeMonoid Y →* G) :
    Nonempty (Decoder V e f) := by
  classical
  obtain ⟨c⟩ := exists_code e he f
  let := Fintype.ofFinite (Option Y)
  let b := Finset.univ.sup (fun z => (c.word z).length)
  have bound (z) : (c.word z).length ≤ b :=
    Finset.le_sup (f := fun z => (c.word z).length) (Finset.mem_univ z)
  have : Finite {s : List X // s.length ≤ b} := (List.finite_length_le X b).to_subtype
  refine ⟨State X b, inferInstance, Code.start b, exec (c.step b),
    fun _ => rfl, exec_append _, ?_, ?_, ?_⟩
  · intro q a
    cases q with
    | none => cases a <;> simp [exec, Code.step]
    | some s =>
      cases a with
      | inr _ => simp [exec, Code.step]
      | inl x =>
        simp only [exec, Code.step, List.append_nil]
        split
        · next h => cases h.choose <;> simp
        · split <;> simp
  · intro w
    induction w with
    | nil => exact ⟨[], rfl⟩
    | cons z w ih =>
      obtain ⟨v, hv⟩ := ih
      refine ⟨c.word z ++ v, ?_⟩
      rw [List.map_append, exec_append, c.word_run b bound]
      simpa using congrArg (fun r => (r.1, z :: r.2)) hv
  · intro v hv
    obtain ⟨s, hs, heq⟩ := c.exec_sound b v ⟨[], Nat.zero_le _⟩ hv
    exact ⟨s, hs, by simpa using heq⟩

end Decoder
end Edt0lWordProblem

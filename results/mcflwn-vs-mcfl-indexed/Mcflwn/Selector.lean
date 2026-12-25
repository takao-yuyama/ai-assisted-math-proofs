import Mcflwn.Spine

/-! The selector rejects bad adjacent heights and checks the first opening.
Only its behavior on concatenations of blocks followed by the separator matters. -/
namespace Mcflwn.Selector

open Letter Block
abbrev Tag (n : ℕ) := Option (Bool × Fin (n+1))
abbrev Prev (n : ℕ) := Option (Tag n)
abbrev State (n : ℕ) := Option (Option (Prev n × Tag n))

variable {n : ℕ}

def start (n : ℕ) : State n := some (some (none, none))

def block : Tag n → Block
  | none => leaf
  | some (true, i) => opening i.val
  | some (false, i) => closing i.val

def tag (n : ℕ) : Block → Option (Tag n)
  | leaf => some none
  | opening i => if h : i < n+1 then some (some (true, ⟨i,h⟩)) else none
  | closing i => if h : i < n+1 then some (some (false, ⟨i,h⟩)) else none

def AgreesWith (n : ℕ) (p : Option Block) (x : Block) : Prop :=
  match p with
  | none => x = opening n
  | some y => Agree y x

instance (p : Option Block) (x : Block) : Decidable (AgreesWith n p x) := by
  unfold AgreesWith
  cases p with
  | none => exact inferInstance
  | some y => cases y <;> cases x <;> simp [Agree] <;> infer_instance

def finish (p : Prev n) (x : Tag n) : State n :=
  if AgreesWith n (p.map block) (block x) then some (some (some x, none)) else none

def step : State n → Letter → State n
  | none, _ => none
  | some none, _ => some none
  | some (some (p,none)), e => finish p none
  | some (some (p,none)), o => some (some (p, some (true,0)))
  | some (some (p,none)), c => some (some (p, some (false,0)))
  | some (some (_,none)), sep => some none
  | some (some (p,some x)), b => finish p (some x)
  | some (some (p,some (s,i))), a =>
    if h : i.val + 1 < n+1 then some (some (p, some (s, ⟨i.val+1,h⟩))) else none
  | _, _ => none

theorem evalFrom_append (q : State n) (u v : Word) :
    evalFrom step q (u ++ v) = evalFrom step (evalFrom step q u) v := List.foldl_append

@[simp] theorem evalFrom_none (w : Word) : evalFrom step (none : State n) w = none := by
  induction w with
  | nil => rfl
  | cons x xs ih => exact ih

@[simp] theorem evalFrom_some_none (w : Word) : evalFrom step (some none : State n) w = some none := by
  induction w with
  | nil => rfl
  | cons x xs ih => exact ih

theorem evalFrom_run (p : Prev n) (s : Bool) (i : ℕ) :
    evalFrom step (some (some (p, some (s,0)))) (run i) =
      if h : i < n+1 then some (some (p, some (s, ⟨i,h⟩))) else none := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [run, List.replicate_succ', evalFrom_append, ← run, ih]
    split
    · simp [evalFrom, step]
    · rename_i h
      rw [evalFrom_none, dite_eq_right (by omega)]

theorem evalFrom_code (p : Prev n) (x : Block) :
    evalFrom step (some (some (p,none))) (code x) =
      match tag n x with
      | none => none
      | some perfectWord => finish p perfectWord := by
  cases x with
  | leaf => rfl
  | opening i =>
    rw [code, evalFrom_append]
    change evalFrom step (evalFrom step (some (some (p, some (true,0)))) (run i)) [b] = _
    rw [evalFrom_run]
    simp only [tag]
    split <;> rfl
  | closing i =>
    rw [code, evalFrom_append]
    change evalFrom step (evalFrom step (some (some (p, some (false,0)))) (run i)) [b] = _
    rw [evalFrom_run]
    simp only [tag]
    split <;> rfl

theorem block_eq_of_tag_eq_some {x : Block} {perfectWord : Tag n} (h : tag n x = some perfectWord) : block perfectWord = x := by
  cases x <;> simp [tag] at h
  · obtain ⟨_, rfl⟩ := h; rfl
  · obtain ⟨_, rfl⟩ := h; rfl
  · subst perfectWord; rfl

def Fits (n : ℕ) (x : Block) : Prop :=
  match x with
  | leaf => True
  | opening i | closing i => i ≤ n

theorem exists_tag_eq_some {x : Block} (h : Fits n x) : ∃ perfectWord, tag n x = some perfectWord := by
  cases x <;> simp [Fits] at h
  · exact ⟨_, dite_eq_left (Nat.lt_succ_of_le h)⟩
  · exact ⟨_, dite_eq_left (Nat.lt_succ_of_le h)⟩
  · exact ⟨_,rfl⟩

def Good (n : ℕ) (p : Option Block) (xs : List Block) : Prop :=
  xs.IsChain Agree ∧ ∀ x ∈ xs.head?, AgreesWith n p x

theorem good_cons (p : Option Block) (x : Block) (xs : List Block) :
    Good n p (x :: xs) ↔ AgreesWith n p x ∧ Good n (some x) xs := by
  simp [Good, List.isChain_cons, AgreesWith]
  tauto

theorem good_of_evalFrom_encode_ne_none (p : Prev n) (xs : List Block)
    (h : evalFrom step (some (some (p,none))) (encode xs) ≠ none) :
    Good n (p.map block) xs := by
  induction xs generalizing p with
  | nil => simp [Good]
  | cons x xs ih =>
    rw [encode_cons, evalFrom_append, evalFrom_code] at h
    cases ht : tag n x with
    | none => simp [ht] at h
    | some perfectWord =>
      rw [ht] at h
      simp only [finish, block_eq_of_tag_eq_some ht] at h
      split at h
      · rename_i he
        rw [good_cons]
        exact ⟨he, by simpa [block_eq_of_tag_eq_some ht] using ih (some perfectWord) h⟩
      · simp at h

theorem exists_evalFrom_encode_eq_some_of_good (p : Prev n) (xs : List Block) (hg : Good n (p.map block) xs)
    (hf : ∀ x ∈ xs, Fits n x) :
    ∃ p', evalFrom step (some (some (p,none))) (encode xs) = some (some (p',none)) := by
  induction xs generalizing p with
  | nil => exact ⟨_,rfl⟩
  | cons x xs ih =>
    obtain ⟨h₁,h₂⟩ := (good_cons _ _ _).mp hg
    obtain ⟨perfectWord,ht⟩ := exists_tag_eq_some (hf x (by simp))
    rw [encode_cons, evalFrom_append, evalFrom_code, ht]
    simp only [finish, block_eq_of_tag_eq_some ht, h₁, ↓reduceIte]
    exact ih (some perfectWord) (by simpa [block_eq_of_tag_eq_some ht] using h₂) (fun x hx => hf x (by simp [hx]))

theorem fits_of_mem_perfect (n : ℕ) : ∀ x ∈ perfect n, Fits n x := by
  induction n with
  | zero => simp [perfect, Fits]
  | succ n ih =>
    intro x hx
    simp only [perfect, List.mem_append, List.mem_singleton] at hx
    rcases hx with ((rfl|h)|h)|rfl
    · simp [Fits]
    · specialize ih x h
      cases x <;> simp [Fits] at ih ⊢ <;> omega
    · specialize ih x h
      cases x <;> simp [Fits] at ih ⊢ <;> omega
    · simp [Fits]

theorem evalFrom_double_perfectWord (hn : 0 < n) : evalFrom step (start n) (double (perfectWord n)) = some none := by
  have hg : Good n none (perfect n) := by simp [Good, isChain_perfect, AgreesWith, hn.ne']
  obtain ⟨p,h⟩ := exists_evalFrom_encode_eq_some_of_good none _ hg (fits_of_mem_perfect n)
  rw [double, evalFrom_append, evalFrom_append, perfectWord, start, h]
  exact evalFrom_some_none _

theorem eq_double_perfectWord_of_evalFrom_eq (hn : 0 < n) (w : Word) (hw : w ∈ copyLanguage)
    (he : evalFrom step (start n) w = evalFrom step (start n) (double (perfectWord n))) :
    w = double (perfectWord n) := by
  obtain ⟨v,hv,rfl⟩ := hw
  obtain ⟨xs,rfl⟩ := exists_encode_eq_of_mem_baseLanguage hv
  rw [evalFrom_double_perfectWord hn, double, evalFrom_append, evalFrom_append, start] at he
  have hg := good_of_evalFrom_encode_ne_none (none : Prev n) xs (by intro h; rw [h, evalFrom_none, evalFrom_none] at he; contradiction)
  have hh : encode xs ∈ perfectLanguage := by
    rw [baseLanguage_eq_perfectLanguage_union_errorLanguage] at hv
    refine hv.resolve_right ?_
    rintro ⟨ys,hy,eq⟩
    exact hy (encode_injective eq ▸ hg.1)
  obtain ⟨k,hk⟩ := hh
  have hxs : perfect k = xs := encode_injective hk
  subst xs
  have h := hg.2
  cases k with
  | zero => simp [AgreesWith] at h
  | succ k =>
    simp [AgreesWith] at h
    subst n
    rfl

theorem card_state_le (n : ℕ) (hn : 0 < n) : Fintype.card (State n) ≤ 40 * n^2 := by
  simp [State, Prev, Tag, Fintype.card_option, Fintype.card_prod]
  have h := Nat.mul_le_mul (show 2 * (n+1) + 1 + 1 ≤ 6*n by omega)
    (show 2 * (n+1) + 1 ≤ 5*n by omega)
  have h' := Nat.mul_le_mul hn hn
  rw [Nat.mul_mul_mul_comm] at h
  rw [Nat.pow_two]
  omega

end Mcflwn.Selector

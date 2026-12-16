import MarkedSubstitution

namespace TreeAdjoiningLanguages.InterchangeCounting
open TreeAdjoiningLanguages.MarkedSubstitution

def cube (m : Nat) := matching (List.replicate m none)

@[simp] theorem cube_empty : cube 0 = [[]] := rfl
theorem cube_succ (m : Nat) : cube (m+1) =
    (cube m).map (false :: ·) ++ (cube m).map (true :: ·) := by
  simp [cube,List.replicate_succ,matching]

theorem cube_nodup (m : Nat) : (cube m).Nodup := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [cube_succ,List.nodup_append]
    have prepend (b : Bool) : ((cube m).map (b :: ·)).Nodup :=
      List.pairwise_map.mpr (ih.imp (by intro a c n e; exact n (List.cons.inj e).2))
    exact ⟨prepend false,prepend true,by simp⟩

theorem cube_mem (m : Nat) (l : List Bool) : l ∈ cube m ↔ l.length = m := by
  induction m generalizing l with
  | zero => simp
  | succ m ih =>
    rw [cube_succ]
    cases l with
    | nil => simp
    | cons b l => cases b <;> simp [ih]

@[simp] theorem cube_length (m : Nat) : (cube m).length = 2^m := by
  rw [cube,matching_size]; simp

def readBits {m : Nat} (l : List Bool) (i : Fin m) : Bool := (l[i.val]?).getD false

theorem readBits_word {m : Nat} (l : List Bool) (hl : l.length = m) :
    (List.finRange m).map (readBits l) = l := by
  apply List.ext_getElem
  · simp [hl]
  · intro i hi hj; simp [readBits,List.getElem?_eq_getElem hj]

def template {A : Type} (indices : List A) (divided base : A → Bool) :=
  indices.map fun c => if divided c then some (base c) else none

theorem fits_template {A : Type} (indices : List A) (divided base x : A → Bool)
    (agrees : ∀ c ∈ indices, divided c = true → x c = base c) :
    Fits (template indices divided base) (indices.map x) := by
  induction indices with
  | nil => trivial
  | cons i l ih =>
    have tail := ih fun c hc => agrees c (List.mem_cons_of_mem _ hc)
    have head := agrees i (by simp)
    cases h : divided i <;> simp_all [template,Fits]

theorem template_free {A : Type} (indices : List A) (divided base : A → Bool) :
    (template indices divided base).count none + indices.countP divided = indices.length := by
  induction indices with
  | nil => rfl
  | cons i l ih =>
    cases h : divided i <;> simp [template,h] at * <;> omega

def box {A B : Type} (xs : List A) (ys : List B) := xs.flatMap fun x => ys.map (x,·)

theorem box_mem {A B : Type} (xs : List A) (ys : List B) (a : A) (b : B) :
    (a,b) ∈ box xs ys ↔ a ∈ xs ∧ b ∈ ys := by simp [box]
@[simp] theorem box_length {A B : Type} (xs : List A) (ys : List B) :
    (box xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [box]
  | cons x xs ih => change (ys.map (x,·) ++ box xs ys).length = _; simp [ih,Nat.add_mul,Nat.add_comm]

theorem uniform_cover {A K : Type} [DecidableEq K] (xs : List A) (nd : xs.Nodup)
    (keys : List K) (assign : A → K) (cap : Nat) (cover : ∀ x ∈ xs, assign x ∈ keys)
    (bound : ∀ k ∈ keys, (xs.filter (fun x => decide (assign x = k))).length ≤ cap) :
    xs.length ≤ keys.length * cap := by
  let fiber := fun k => xs.filter (fun x => decide (assign x = k))
  have incl : xs ⊆ keys.flatMap fiber := by
    intro x hx
    exact List.mem_flatMap.mpr ⟨assign x,cover x hx,List.mem_filter.mpr ⟨hx,by simp⟩⟩
  apply Nat.le_trans (nd.length_le_of_subset incl)
  have each : ∀ k ∈ keys, (fiber k).length ≤ cap := bound
  clear cover incl bound
  induction keys with
  | nil => simp
  | cons a ks ih =>
    have head := each a (by simp)
    have tail := ih fun k hk => each k (List.mem_cons_of_mem _ hk)
    simp [Nat.add_mul] at *; omega

end TreeAdjoiningLanguages.InterchangeCounting

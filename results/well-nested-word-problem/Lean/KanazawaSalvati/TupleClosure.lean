import KanazawaSalvati.Regroup
import Lean.Elab.Tactic.Omega

/-!
The three combinatorial generation operations, for an arbitrary set `M` of
insertion words. `TupleClosure` has exactly the three constructors in the
Introduction. `UniversalTuples` additionally has the unary regrouping rule
of Gψ[r].  Arity and admissible insertion positions are checked in every rule.
-/

namespace WellNestedWordProblem.MCFG

abbrev Sides (α : Type*) := List (Option α × Option α)

def sideWord {α : Type*} (sides : Sides α) : WellNestedMCFG.Word α :=
  sides.flatMap (fun p => p.1.toList ++ p.2.toList)

def surround {α : Type*} : Sides α → WellNestedMCFG.Tuple α → WellNestedMCFG.Tuple α
  | [], _ => []
  | _, [] => []
  | (a, b) :: sides, w :: ws => (a.toList ++ w ++ b.toList) :: surround sides ws

theorem surround_length {α : Type*} {sides : Sides α} {ws : WellNestedMCFG.Tuple α}
    (h : sides.length = ws.length) : (surround sides ws).length = ws.length := by
  induction sides generalizing ws with
  | nil =>
    have hw : ws = [] := List.length_eq_zero_iff.mp h.symm
    subst ws
    rfl
  | cons p sides ih =>
    cases ws with
    | nil => simp at h
    | cons w ws =>
      cases p
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp [surround, ih h]

theorem value_surround {α β : Type*} [AddCommMonoid β]
    (weight : α → β) {sides : Sides α} {ws : WellNestedMCFG.Tuple α}
    (h : sides.length = ws.length) :
    value weight (surround sides ws).flatten =
      value weight (sideWord sides) + value weight ws.flatten := by
  induction sides generalizing ws with
  | nil =>
    have : ws = [] := List.length_eq_zero_iff.mp h.symm
    subst ws
    simp [surround, sideWord]
  | cons p sides ih =>
    cases ws with
    | nil => simp at h
    | cons w ws =>
      cases p
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp [surround, sideWord, ih h, add_assoc, add_comm, add_left_comm]

inductive TupleClosure {α : Type*} (M : WellNestedMCFG.Language α) (r : ℕ) : WellNestedMCFG.Tuple α → Prop
  | empty : TupleClosure M r (List.replicate r [])
  | letter {ws : WellNestedMCFG.Tuple α} (sides : Sides α)
      (h : TupleClosure M r ws) (hs : sides.length = r) (hm : sideWord sides ∈ M) :
      TupleClosure M r (surround sides ws)
  | binary {u v out : WellNestedMCFG.Tuple α} (i : ℕ)
      (hu : TupleClosure M r u) (hv : TupleClosure M r v) (hi : i ≤ r)
      (hreg : Regroup (insertTuple u v i) out) (hout : out.length = r) :
      TupleClosure M r out

namespace TupleClosure

theorem arity {α : Type*} {M : WellNestedMCFG.Language α} {r : ℕ} {ws : WellNestedMCFG.Tuple α}
    (h : TupleClosure M r ws) : ws.length = r := by
  induction h with
  | empty => simp
  | letter sides _ hs _ ih => exact (surround_length (hs.trans ih.symm)).trans ih
  | binary _ _ _ _ _ hout _ _ => exact hout

theorem regroup {α : Type*} {M : WellNestedMCFG.Language α} {r : ℕ} (hr : 0 < r)
    {ws out : WellNestedMCFG.Tuple α} (h : TupleClosure M r ws)
    (hreg : Regroup ws out) (hout : out.length = r) : TupleClosure M r out := by
  have ho : out ≠ [] := by intro he; simp [he] at hout; omega
  have hh := hreg.append_empty_input ho r
  have hi : insertTuple ws (List.replicate r []) r = ws ++ List.replicate r [] := by
    simp [insertTuple, ← h.arity]
  exact .binary r h .empty (Nat.le_refl r) (hi ▸ hh) hout

theorem neutral {α β : Type*} [AddCommMonoid β] (weight : α → β)
    {M : WellNestedMCFG.Language α} (hM : M ⊆ kernel weight) {r : ℕ} {ws : WellNestedMCFG.Tuple α}
    (h : TupleClosure M r ws) : value weight ws.flatten = 0 := by
  induction h with
  | empty => simp
  | letter sides hw hs hm ih =>
    rw [value_surround weight (hs.trans hw.arity.symm), hM hm, ih, add_zero]
  | binary i hu hv hi hreg hout ihu ihv =>
    rw [hreg.flatten_eq, value_perm weight (flatten_insertTuple_perm _ _ i),
      value_append, ihu, ihv, add_zero]

end TupleClosure

inductive UniversalTuples {α : Type*} (M : WellNestedMCFG.Language α) (r : ℕ) : WellNestedMCFG.Tuple α → Prop
  | empty : UniversalTuples M r (List.replicate r [])
  | letter {ws : WellNestedMCFG.Tuple α} (sides : Sides α)
      (h : UniversalTuples M r ws) (hs : sides.length = r) (hm : sideWord sides ∈ M) :
      UniversalTuples M r (surround sides ws)
  | regroup {ws out : WellNestedMCFG.Tuple α} (h : UniversalTuples M r ws)
      (hreg : Regroup ws out) (hout : out.length = r) : UniversalTuples M r out
  | binary {u v out : WellNestedMCFG.Tuple α} (i : ℕ)
      (hu : UniversalTuples M r u) (hv : UniversalTuples M r v) (hi : i ≤ r)
      (hreg : Regroup (insertTuple u v i) out) (hout : out.length = r) :
      UniversalTuples M r out

theorem universalTuples_iff_tupleClosure {α : Type*} {M : WellNestedMCFG.Language α} {r : ℕ}
    (hr : 0 < r) (ws : WellNestedMCFG.Tuple α) : UniversalTuples M r ws ↔ TupleClosure M r ws := by
  constructor
  · intro h
    induction h with
    | empty => exact .empty
    | letter sides _ hs hm ih => exact .letter sides ih hs hm
    | regroup _ hreg hout ih => exact ih.regroup hr hreg hout
    | binary i _ _ hi hreg hout ihu ihv => exact .binary i ihu ihv hi hreg hout
  · intro h
    induction h with
    | empty => exact .empty
    | letter sides _ hs hm ih => exact .letter sides ih hs hm
    | binary i _ _ hi hreg hout ihu ihv => exact .binary i ihu ihv hi hreg hout

def tupleLanguage {α : Type*} (P : WellNestedMCFG.Tuple α → Prop) : WellNestedMCFG.Language α :=
  {w | ∃ ws, P ws ∧ ws.flatten = w}

def universalLanguage {α β : Type*} [AddCommMonoid β]
    (weight : α → β) (r : ℕ) : WellNestedMCFG.Language α :=
  tupleLanguage (UniversalTuples (minimalNeutral weight) r)

theorem universalLanguage_subset_kernel {α β : Type*} [AddCommMonoid β]
    (weight : α → β) {r : ℕ} (hr : 0 < r) :
    universalLanguage weight r ⊆ kernel weight := by
  rintro w ⟨ws, hws, rfl⟩
  have hc := (universalTuples_iff_tupleClosure hr ws).mp hws
  exact hc.neutral weight (fun _ hu => hu.1.2)

end WellNestedWordProblem.MCFG

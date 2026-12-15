import Mathlib.Data.List.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Analysis.Normed.Group.Basic

/-! A first return cut in a normal form of Aho indexed derivations.
A frame above an *arbitrary* unknown suffix may contain further pushes and forks.
At its boundary each hole carries its own independent derivation from that suffix. -/
namespace Marsh.ReturnReplay

universe u v z
variable {N : Type u} {F : Type v} {T : Type z}

inductive Rule (N : Type u) (F : Type v) (T : Type z)
  | finish (a : N) (w : List T)
  | pass (a b : N)
  | branch (a b c : N)
  | push (a b : N) (f : F)
  | pop (a : N) (f : F) (b : N)

abbrev Grammar (N : Type u) (F : Type v) (T : Type z) := Rule N F T → Prop
abbrev Pattern (T : Type z) (N : Type u) := List (Sum T N)

inductive Derives (G : Grammar N F T) : N → List F → List T → Prop
  | finish {a w σ} : G (.finish a w) → Derives G a σ w
  | pass {a b σ w} : G (.pass a b) → Derives G b σ w → Derives G a σ w
  | branch {a b c σ x y} : G (.branch a b c) → Derives G b σ x → Derives G c σ y →
      Derives G a σ (x ++ y)
  | push {a b f σ w} : G (.push a b f) → Derives G b (f :: σ) w → Derives G a σ w
  | pop {a b f σ w} : G (.pop a f b) → Derives G b σ w → Derives G a (f :: σ) w

/-- Treat the first visit to the unknown suffix as a hole, without performing any step there. -/
inductive Above (G : Grammar N F T) : N → List F → Pattern T N → Prop
  | hole (a : N) : Above G a [] [.inr a]
  | finish {a w f ξ} : G (.finish a w) → Above G a (f :: ξ) (w.map Sum.inl)
  | pass {a b f ξ p} : G (.pass a b) → Above G b (f :: ξ) p → Above G a (f :: ξ) p
  | branch {a b c f ξ p r} : G (.branch a b c) → Above G b (f :: ξ) p →
      Above G c (f :: ξ) r → Above G a (f :: ξ) (p ++ r)
  | push {a b f g ξ p} : G (.push a b g) → Above G b (g :: f :: ξ) p → Above G a (f :: ξ) p
  | pop {a b f ξ p} : G (.pop a f b) → Above G b ξ p → Above G a (f :: ξ) p

/-- Every hole independently chooses its terminal continuation on the same stack. -/
inductive Fills (G : Grammar N F T) (σ : List F) : Pattern T N → List T → Prop
  | nil : Fills G σ [] []
  | literal {p w} (t : T) : Fills G σ p w → Fills G σ (.inl t :: p) (t :: w)
  | hole {a p x y} : Derives G a σ x → Fills G σ p y → Fills G σ (.inr a :: p) (x ++ y)

variable {G : Grammar N F T}

theorem Fills.append {σ : List F} {p r : Pattern T N} {x y : List T}
    (hx : Fills G σ p x) (hy : Fills G σ r y) : Fills G σ (p ++ r) (x ++ y) := by
  induction hx with
  | nil => simpa using hy
  | literal t h ih => exact .literal t ih
  | hole h₁ h₂ ih => simpa only [List.cons_append, List.append_assoc] using Fills.hole h₁ ih

theorem Fills.split {σ : List F} (p r : Pattern T N) {w : List T}
    (h : Fills G σ (p ++ r) w) :
    ∃ x y, w = x ++ y ∧ Fills G σ p x ∧ Fills G σ r y := by
  induction p generalizing w with
  | nil => exact ⟨[], w, rfl, .nil, h⟩
  | cons sym p ih =>
    cases sym with
    | inl t =>
      cases h with
      | literal _ h =>
        obtain ⟨x, y, rfl, hx, hy⟩ := ih h
        exact ⟨t :: x, y, rfl, .literal t hx, hy⟩
    | inr a =>
      cases h with
      | hole h₁ h₂ =>
        obtain ⟨x, y, rfl, hx, hy⟩ := ih h₂
        exact ⟨_ ++ x, y, (List.append_assoc ..).symm, .hole h₁ hx, hy⟩

theorem Fills.literals (σ : List F) (w : List T) : Fills G σ (w.map Sum.inl) w := by
  induction w with
  | nil => exact .nil
  | cons t w ih => exact .literal t ih

theorem Fills.literal_value {σ : List F} (w : List T) {v : List T}
    (h : Fills G σ (w.map Sum.inl) v) : v = w := by
  induction w generalizing v with
  | nil => cases h; rfl
  | cons t w ih =>
    cases h with
    | literal _ h => exact congrArg (t :: ·) (ih h)

private theorem whole_as_hole {a : N} {σ : List F} {w : List T} (h : Derives G a σ w) :
    ∃ p, Above G a [] p ∧ Fills G σ p w :=
  ⟨_, .hole a, by simpa using Fills.hole h (Fills.nil (G := G) (σ := σ))⟩

theorem Derives.cut {a : N} {stack : List F} {w : List T} (h : Derives G a stack w)
    (ξ σ : List F) (hstack : stack = ξ ++ σ) :
    ∃ p, Above G a ξ p ∧ Fills G σ p w := by
  induction h generalizing ξ σ with
  | finish hr =>
    cases ξ with
    | nil => subst_vars; exact whole_as_hole (.finish hr)
    | cons f ξ => exact ⟨_, .finish hr, Fills.literals _ _⟩
  | pass hr h ih =>
    cases ξ with
    | nil => subst_vars; exact whole_as_hole (.pass hr h)
    | cons f ξ =>
      obtain ⟨p, hp, hw⟩ := ih _ _ hstack
      exact ⟨p, .pass hr hp, hw⟩
  | branch hr hl hh ihl ihh =>
    cases ξ with
    | nil => subst_vars; exact whole_as_hole (.branch hr hl hh)
    | cons f ξ =>
      obtain ⟨p, hp, hx⟩ := ihl _ _ hstack
      obtain ⟨r, hr', hy⟩ := ihh _ _ hstack
      exact ⟨p ++ r, .branch hr hp hr', hx.append hy⟩
  | @push a b g stack w hr h ih =>
    cases ξ with
    | nil => subst_vars; exact whole_as_hole (.push hr h)
    | cons f ξ =>
      obtain ⟨p, hp, hw⟩ := ih (g :: f :: ξ) σ (congrArg (g :: ·) hstack)
      exact ⟨p, .push hr hp, hw⟩
  | @pop a b g stack w hr h ih =>
    cases ξ with
    | nil => simp only [List.nil_append] at hstack; subst σ; exact whole_as_hole (.pop hr h)
    | cons f ξ =>
      obtain ⟨rfl, he⟩ := List.cons.inj hstack
      obtain ⟨p, hp, hw⟩ := ih ξ σ he
      exact ⟨p, .pop hr hp, hw⟩

theorem Above.replay {a : N} {ξ : List F} {p : Pattern T N} (upper : Above G a ξ p)
    (σ : List F) {w : List T} (fill : Fills G σ p w) : Derives G a (ξ ++ σ) w := by
  induction upper generalizing w with
  | hole a =>
    cases fill with
    | hole ha rest => cases rest; simpa using ha
  | finish hr => exact (Fills.literal_value _ fill) ▸ Derives.finish hr
  | pass hr _ ih => exact .pass hr (ih fill)
  | @branch a b c f ξ p r hr _ _ ihl ihr =>
    obtain ⟨x, y, rfl, hx, hy⟩ := fill.split p r
    exact .branch hr (ihl hx) (ihr hy)
  | push hr _ ih => exact .push hr (ih fill)
  | pop hr _ ih => exact .pop hr (ih fill)

/-- A single observed yield determines a reusable frame pattern. Every independent
filling at any other suffix returns a genuine derivation at the new parent stack. -/
theorem cut_and_replay {a : N} {f : F} {σ : List F} {w : List T}
    (h : Derives G a (f :: σ) w) :
    ∃ p : Pattern T N, Above G a [f] p ∧ Fills G σ p w ∧
      ∀ (τ : List F) (v : List T), Fills G τ p v → Derives G a (f :: τ) v := by
  obtain ⟨p, hp, hf⟩ := h.cut [f] σ rfl
  exact ⟨p, hp, hf, fun τ _ hv => hp.replay τ hv⟩

#print axioms cut_and_replay

/-- Replace every hole in an upper pattern by its own frame above the next suffix. -/
inductive Grafts (G : Grammar N F T) (δ : List F) : Pattern T N → Pattern T N → Prop
  | nil : Grafts G δ [] []
  | literal {p r} (t : T) : Grafts G δ p r → Grafts G δ (.inl t :: p) (.inl t :: r)
  | slot {a p x y} : Above G a δ x → Grafts G δ p y → Grafts G δ (.inr a :: p) (x ++ y)

theorem Grafts.append {δ : List F} {p r x y : Pattern T N}
    (hx : Grafts G δ p x) (hy : Grafts G δ r y) : Grafts G δ (p ++ r) (x ++ y) := by
  induction hx with
  | nil => simpa using hy
  | literal t h ih => exact .literal t ih
  | slot _ _ ih => simpa only [List.cons_append, List.append_assoc] using Grafts.slot ‹_› ih

theorem Grafts.literals (δ : List F) (w : List T) :
    Grafts G δ (w.map Sum.inl) (w.map Sum.inl) := by
  induction w with
  | nil => exact .nil
  | cons t w ih => exact .literal t ih

private theorem graft_whole {a : N} {δ : List F} {p : Pattern T N} (u : Above G a δ p) :
    ∃ mid, Above G a [] mid ∧ Grafts G δ mid p :=
  ⟨_, .hole a, by simpa using Grafts.slot u (Grafts.nil (G := G) (δ := δ))⟩

/-- Every frame above two successive stack segments factors into the first-return
frame of the top segment and the independent continuations for the next segment. -/
theorem Above.factor {a : N} {stack : List F} {p : Pattern T N} (u : Above G a stack p)
    (ξ δ : List F) (hs : stack = ξ ++ δ) :
    ∃ mid, Above G a ξ mid ∧ Grafts G δ mid p := by
  induction u generalizing ξ δ with
  | hole b =>
    cases ξ with
    | nil => simp only [List.nil_append] at hs; subst δ; exact graft_whole (.hole b)
    | cons f ξ => simp at hs
  | finish hr =>
    cases ξ with
    | nil => subst_vars; exact graft_whole (.finish hr)
    | cons f ξ => exact ⟨_, .finish hr, Grafts.literals _ _⟩
  | pass hr h ih =>
    cases ξ with
    | nil => subst_vars; exact graft_whole (.pass hr h)
    | cons f ξ =>
      obtain ⟨mid, hm, hg⟩ := ih _ _ hs
      exact ⟨mid, .pass hr hm, hg⟩
  | branch hr hl hh ihl ihh =>
    cases ξ with
    | nil => subst_vars; exact graft_whole (.branch hr hl hh)
    | cons f ξ =>
      obtain ⟨left, hl', gl⟩ := ihl _ _ hs
      obtain ⟨right, hr', gr⟩ := ihh _ _ hs
      exact ⟨left ++ right, .branch hr hl' hr', gl.append gr⟩
  | @push a b f g zs p hr h ih =>
    cases ξ with
    | nil => subst_vars; exact graft_whole (.push hr h)
    | cons f' ξ =>
      obtain ⟨mid, hm, hg⟩ := ih (g :: f' :: ξ) δ (congrArg (g :: ·) hs)
      exact ⟨mid, .push hr hm, hg⟩
  | @pop a b f zs p hr h ih =>
    cases ξ with
    | nil => subst_vars; exact graft_whole (.pop hr h)
    | cons f' ξ =>
      obtain ⟨rfl, he⟩ := List.cons.inj hs
      obtain ⟨mid, hm, hg⟩ := ih ξ δ he
      exact ⟨mid, .pop hr hm, hg⟩

/-- An actual lower filling splits along precisely the frontiers created by a graft. -/
theorem Grafts.fill {δ σ : List F} {mid low : Pattern T N}
    (hg : Grafts G δ mid low) {w : List T} (hw : Fills G σ low w) :
    Fills G (δ ++ σ) mid w := by
  induction hg generalizing w with
  | nil => cases hw; exact .nil
  | literal t hx ih => cases hw with | literal _ rest => exact .literal t (ih rest)
  | @slot a p x y hu _ ih =>
    obtain ⟨u, v, rfl, h₁, h₂⟩ := hw.split x y
    exact .hole (hu.replay _ h₁) (ih h₂)

#print axioms Above.factor
#print axioms Grafts.fill

/-- A successful outside context, with the yields of all siblings recorded. -/
inductive Context (G : Grammar N F T) (start : N) (initial : List F) :
    N → List F → List T → List T → Prop
  | root : Context G start initial start initial [] []
  | pass {a b σ l r} : Context G start initial a σ l r → G (.pass a b) →
      Context G start initial b σ l r
  | left {a b c σ l r y} : Context G start initial a σ l r → G (.branch a b c) →
      Derives G c σ y → Context G start initial b σ l (y ++ r)
  | right {a b c σ l r x} : Context G start initial a σ l r → G (.branch a b c) →
      Derives G b σ x → Context G start initial c σ (l ++ x) r
  | push {a b f σ l r} : Context G start initial a σ l r → G (.push a b f) →
      Context G start initial b (f :: σ) l r
  | pop {a b f σ l r} : Context G start initial a (f :: σ) l r → G (.pop a f b) →
      Context G start initial b σ l r

theorem Context.substitute {start a : N} {initial σ : List F} {l r : List T}
    (c : Context G start initial a σ l r) {w : List T} (hw : Derives G a σ w) :
    Derives G start initial (l ++ w ++ r) := by
  induction c generalizing w with
  | root => simpa using hw
  | pass _ hr ih => exact ih (.pass hr hw)
  | left _ hr hy ih => simpa only [List.append_assoc] using ih (.branch hr hw hy)
  | right _ hr hx ih => simpa only [List.append_assoc] using ih (.branch hr hx hw)
  | push _ hr ih => exact ih (.push hr hw)
  | pop _ hr ih => exact ih (.pop hr hw)

universe u₁
variable {V : Type u₁}

def displacement [AddCommGroup V] (letter : T → V) (w : List T) : V := (w.map letter).sum

@[simp] theorem displacement_append [AddCommGroup V] (letter : T → V) (u v : List T) :
    displacement letter (u ++ v) = displacement letter u + displacement letter v := by
  simp [displacement]

theorem Context.equal_displacement [AddCommGroup V] {start a : N} {initial σ : List F}
    {l r x y : List T} (c : Context G start initial a σ l r) (letter : T → V)
    (sound : ∀ w, Derives G start initial w → displacement letter w = 0)
    (hx : Derives G a σ x) (hy : Derives G a σ y) :
    displacement letter x = displacement letter y := by
  have h := (sound _ (c.substitute hx)).trans (sound _ (c.substitute hy)).symm
  simpa only [displacement_append, add_left_inj, add_right_inj] using h

/-- The actual yield is recorded independently at every return, including copies of one label. -/
inductive Piece (T : Type z) (N : Type u)
  | literal (t : T)
  | slot (a : N) (actual : List T)

namespace Piece

def symbol : Piece T N → Sum T N
  | .literal t => .inl t
  | .slot a _ => .inr a

def actual : Piece T N → List T
  | .literal t => [t]
  | .slot _ w => w

def Valid (G : Grammar N F T) (σ : List F) : Piece T N → Prop
  | .literal _ => True
  | .slot a w => Derives G a σ w

def gap (keep : N → List T → Bool) : Piece T N → List T
  | .literal t => [t]
  | .slot a w => if keep a w then w else []

def pending (keep : N → List T → Bool) : Piece T N → List N
  | .literal _ => []
  | .slot a w => if keep a w then [] else [a]

def replace (keep : N → List T → Bool) (rep : N → List T) : Piece T N → List T
  | .literal t => [t]
  | .slot a w => if keep a w then w else rep a

end Piece

theorem Fills.record {σ : List F} {p : Pattern T N} {w : List T}
    (h : Fills G σ p w) : ∃ pieces : List (Piece T N),
      pieces.map Piece.symbol = p ∧ pieces.flatMap Piece.actual = w ∧
      ∀ piece ∈ pieces, Piece.Valid G σ piece := by
  induction h with
  | nil => exact ⟨[], rfl, rfl, by simp⟩
  | literal t _ ih =>
    obtain ⟨pieces, rfl, rfl, ok⟩ := ih
    exact ⟨.literal t :: pieces, rfl, by simp [Piece.actual], by simpa [Piece.Valid] using ok⟩
  | hole hx _ ih =>
    obtain ⟨pieces, rfl, rfl, ok⟩ := ih
    exact ⟨.slot _ _ :: pieces, rfl, rfl, by simpa [Piece.Valid] using And.intro hx ok⟩

theorem fill_replacements (pieces : List (Piece T N)) (τ : List F)
    (keep : N → List T → Bool) (rep : N → List T)
    (ok : ∀ a w, Piece.slot a w ∈ pieces → Derives G a τ (if keep a w then w else rep a)) :
    Fills G τ (pieces.map Piece.symbol) (pieces.flatMap (Piece.replace keep rep)) := by
  induction pieces with
  | nil => exact .nil
  | cons p ps ih =>
    have tail := ih (fun a w h => ok a w (List.mem_cons_of_mem _ h))
    cases p with
    | literal t => exact .literal t tail
    | slot a w => exact .hole (ok a w (by simp)) tail

theorem replacement_displacement [AddCommGroup V] (letter : T → V)
    (keep : N → List T → Bool) (rep : N → List T) (pieces : List (Piece T N)) :
    displacement letter (pieces.flatMap (Piece.replace keep rep)) =
    displacement letter (pieces.flatMap (Piece.gap keep)) +
      ((pieces.flatMap (Piece.pending keep)).map (fun a => displacement letter (rep a))).sum := by
  induction pieces with
  | nil => simp [displacement]
  | cons p ps ih =>
    cases p with
    | literal t =>
      simpa [Piece.replace, Piece.gap, Piece.pending, displacement, add_assoc] using (congrArg (letter t + ·) ih)
    | slot a w =>
      cases hk : keep a w <;>
        simp [Piece.replace, Piece.gap, Piece.pending, hk, ih, add_assoc, add_left_comm]

/-- The exact gap identity at a representative suffix that occurs in a successful context.
The recorded literal/retained words stay fixed and each other slot contributes once. -/
theorem representative_gap [AddCommGroup V] (letter : T → V) (keep : N → List T → Bool)
    (rep : N → List T) (pieces : List (Piece T N)) {a start : N} {f : F}
    {τ initial : List F} {l r witness : List T}
    (upper : Above G a [f] (pieces.map Piece.symbol))
    (ok : ∀ b w, Piece.slot b w ∈ pieces → Derives G b τ (if keep b w then w else rep b))
    (context : Context G start initial a (f :: τ) l r)
    (sound : ∀ w, Derives G start initial w → displacement letter w = 0)
    (hw : Derives G a (f :: τ) witness) :
    displacement letter (pieces.flatMap (Piece.gap keep)) =
      displacement letter witness -
        ((pieces.flatMap (Piece.pending keep)).map (fun b => displacement letter (rep b))).sum := by
  have hr := upper.replay τ (fill_replacements pieces τ keep rep ok)
  have hd := context.equal_displacement letter sound hr hw
  rw [replacement_displacement] at hd
  exact eq_sub_of_add_eq hd

#print axioms Fills.record
#print axioms representative_gap

/-- All words of length at most h have a representation in this finite type. -/
abbrev Short (T : Type z) (h : ℕ) := (n : Fin (h+1)) × (Fin n.val → T)

def shortCode {w : List T} {h : ℕ} (hw : w.length ≤ h) : Short T h :=
  ⟨⟨w.length, Nat.lt_succ_of_le hw⟩, w.get⟩

def shortWord {h : ℕ} (s : Short T h) := List.ofFn s.2

theorem decode_short {w : List T} {h : ℕ} (hw : w.length ≤ h) :
    shortWord (shortCode hw) = w := by simp [shortCode, shortWord]

/-- Productivity is recorded separately, since some productive symbols have no short yield. -/
def profile (G : Grammar N F T) (h : ℕ) (σ : List F) :
    (N → Prop) × (N → Short T h → Prop) :=
  ⟨fun a => ∃ w, Derives G a σ w, fun a s => Derives G a σ (shortWord s)⟩

theorem profile_preserves_short {h : ℕ} {σ τ : List F} (same : profile G h σ = profile G h τ)
    {a : N} {w : List T} (hw : w.length ≤ h) (actual : Derives G a σ w) :
    Derives G a τ w := by
  have he := congrArg (fun p => p.2 a (shortCode hw)) same
  simpa [profile, decode_short] using (he.mp (by simpa [profile, decode_short] using actual))

theorem profile_preserves_productive {h : ℕ} {σ τ : List F}
    (same : profile G h σ = profile G h τ) {a : N} {w : List T} (actual : Derives G a σ w) :
    ∃ v, Derives G a τ v := by
  have he := congrArg (fun p => p.1 a) same
  exact he.mp ⟨w, actual⟩

/-- The representative comes from the input sequence itself. Its context is therefore available. -/
theorem representative_in_sequence [Finite N] [Finite F] [Finite T]
    (G : Grammar N F T) (h : ℕ) (a : ℕ → N) (f : ℕ → F) (σ : ℕ → List F) :
    ∃ k : ℕ, Set.Infinite {i : ℕ | a i = a k ∧ f i = f k ∧ profile G h (σ i) = profile G h (σ k)} := by
  let code := fun i => (a i, f i, profile G h (σ i))
  obtain ⟨z, hz⟩ := Finite.exists_infinite_fiber code
  let he : (code ⁻¹' {z} : Set ℕ).Infinite := Set.infinite_coe_iff.mp hz
  obtain ⟨k, hk⟩ := he.nonempty
  refine ⟨k, he.mono ?_⟩
  intro j hj
  change code j = z at hj
  change code k = z at hk
  simpa [code] using hj.trans hk.symm

noncomputable def canonicalWord (G : Grammar N F T) (τ : List F) (a : N) : List T := by
  classical
  exact if h : ∃ w, Derives G a τ w then h.choose else []

theorem canonicalWord_valid {a : N} {τ : List F} (ha : ∃ w, Derives G a τ w) :
    Derives G a τ (canonicalWord G τ a) := by
  classical
  simpa [canonicalWord, ha] using ha.choose_spec

/-- Knowing the short-word profile suffices to transfer every occurrence marked for retention. -/
theorem profile_replacements {h : ℕ} {σ τ : List F}
    (same : profile G h σ = profile G h τ) (pieces : List (Piece T N)) (keep : N → List T → Bool)
    (ok : ∀ p ∈ pieces, Piece.Valid G σ p)
    (short : ∀ a w, Piece.slot a w ∈ pieces → keep a w = true → w.length ≤ h) :
    ∀ a w, Piece.slot a w ∈ pieces →
      Derives G a τ (if keep a w then w else canonicalWord G τ a) := by
  intro a w hp
  have hw : Derives G a σ w := ok _ hp
  cases hk : keep a w with
  | false => simpa using canonicalWord_valid (profile_preserves_productive same hw)
  | true => simpa using profile_preserves_short same (short _ _ hp hk) hw

private theorem norm_sum_representatives [SeminormedAddCommGroup V]
    (value : N → V) (M : ℝ) (bounded : ∀ a, ‖value a‖ ≤ M) (labels : List N) :
    ‖(labels.map value).sum‖ ≤ labels.length * M := by
  induction labels with
  | nil => simp
  | cons a labels ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ ‖value a‖ + ‖(labels.map value).sum‖ := norm_add_le _ _
      _ ≤ M + labels.length * M := add_le_add (bounded _) ih
      _ = _ := by rw [add_mul, one_mul, add_comm]

/-- Quantitative replay: only the number of *unfrozen* returns enters the error bound.
Neither tree depth nor the number of short frozen returns appears. -/
theorem gap_bound_of_profile [SeminormedAddCommGroup V]
    (letter : T → V) (keep : N → List T → Bool) (pieces : List (Piece T N)) {h : ℕ}
    {a start : N} {f : F} {σ τ initial : List F} {l r witness : List T}
    (same : profile G h σ = profile G h τ) (ok : ∀ p ∈ pieces, Piece.Valid G σ p)
    (short : ∀ b w, Piece.slot b w ∈ pieces → keep b w = true → w.length ≤ h)
    (upper : Above G a [f] (pieces.map Piece.symbol))
    (context : Context G start initial a (f :: τ) l r)
    (sound : ∀ w, Derives G start initial w → displacement letter w = 0)
    (hw : Derives G a (f :: τ) witness)
    (M : ℝ) (bound : ∀ b, ‖displacement letter (canonicalWord G τ b)‖ ≤ M) :
    ‖displacement letter (pieces.flatMap (Piece.gap keep))‖ ≤
      ‖displacement letter witness‖ + (pieces.flatMap (Piece.pending keep)).length * M := by
  rw [representative_gap letter keep (canonicalWord G τ) pieces upper
    (profile_replacements same pieces keep ok short) context sound hw]
  exact (norm_sub_le ..).trans (add_le_add_right (norm_sum_representatives _ M bound _) _)

#print axioms representative_in_sequence
#print axioms gap_bound_of_profile

/-! Fixed nonterminal budget: flags with the same pop table can be identified. -/

abbrev PopTable (N : Type u) := N → N → Prop

def popTable (G : Grammar N F T) (f : F) : PopTable N := fun a b => G (.pop a f b)

def compressed (G : Grammar N F T) : Grammar N (PopTable N) T
  | .finish a w => G (.finish a w)
  | .pass a b => G (.pass a b)
  | .branch a b c => G (.branch a b c)
  | .push a b table => ∃ f, popTable G f = table ∧ G (.push a b f)
  | .pop a table b => table a b

theorem Derives.compress {a : N} {σ : List F} {w : List T} (h : Derives G a σ w) :
    Derives (compressed G) a (σ.map (popTable G)) w := by
  induction h with
  | finish hr => exact .finish hr
  | pass hr _ ih => exact .pass hr ih
  | branch hr _ _ ihl ihr => exact .branch hr ihl ihr
  | @push a b f σ w hr _ ih => exact .push ⟨f,rfl,hr⟩ ih
  | pop hr _ ih => exact .pop hr ih

/-- Any concrete realization of the inherited stack works, also when it is
copied into multiple children. Only a newly pushed flag needs to be chosen. -/
theorem decompress {a : N} {tables : List (PopTable N)} {w : List T}
    (h : Derives (compressed G) a tables w) (σ : List F)
    (realizes : σ.map (popTable G) = tables) : Derives G a σ w := by
  induction h generalizing σ with
  | finish hr => exact .finish hr
  | pass hr _ ih => exact .pass hr (ih _ realizes)
  | branch hr _ _ ihl ihr => exact .branch hr (ihl _ realizes) (ihr _ realizes)
  | push hr _ ih =>
    obtain ⟨f,rfl,allowed⟩ := hr
    exact .push allowed (ih (f :: σ) (by simp [realizes]))
  | pop hr _ ih =>
    cases σ with
    | nil => simp at realizes
    | cons f σ =>
      obtain ⟨rfl,tail⟩ := List.cons.inj realizes
      exact .pop hr (ih _ tail)

theorem compressed_generates_iff (a : N) (w : List T) :
    Derives (compressed G) a [] w ↔ Derives G a [] w :=
  ⟨fun h => decompress h [] rfl, fun h => h.compress⟩

#print axioms compressed_generates_iff

end Marsh.ReturnReplay

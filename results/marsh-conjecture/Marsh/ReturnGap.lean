import Marsh.ReturnReplay
import Marsh.ReturnRadial

/-!
# Uniform one-frame displacement on a rounded radial word

A successful one-frame derivation records its literal pieces, actual return
words and successful outer context. The grid records the endpoints of its
positive-length returns. The two records agree as a multiset of pairs
(nonterminal, number of letters), so empty slots do not affect counts or mass.
All lengths here are unnormalized until they are explicitly divided by the
word size. Labels and the grammar's stack and terminal alphabets are fixed.
-/
namespace Marsh.ReturnGap

open Filter Set
open scoped Topology BigOperators
open Marsh.ReturnReplay Marsh.ReturnRadial Marsh.EqualChordMass

universe u v w

variable {N : Type u} {F : Type v} {T : Type w}

/-- Each positive-length return contributes one entry, including every copy of a label. -/
def slotSizes : List (Piece T N) → Multiset (N × ℕ)
  | [] => 0
  | .literal _ :: ps => slotSizes ps
  | .slot B w :: ps => if w.length = 0 then slotSizes ps else (B,w.length) ::ₘ slotSizes ps

noncomputable def tally {X : Type*} (f : X → ℝ) : Multiset X →+ ℝ where
  toFun m := (m.map f).sum
  map_zero' := by simp
  map_add' _ _ := by simp

private theorem tally_apply {X : Type*} (f : X → ℝ) (m : Multiset X) :
    tally f m = (m.map f).sum := rfl

@[simp] private theorem tally_cons {X : Type*} (f : X → ℝ) (x : X) (m : Multiset X) :
    tally f (x ::ₘ m) = f x + tally f m := by simp only [tally_apply, Multiset.map_cons, Multiset.sum_cons]

def shortAtMost (h : ℕ) (_ : N) (w : List T) : Bool := decide (w.length ≤ h)
def shortBelow (h : ℕ) (_ : N) (w : List T) : Bool := decide (w.length < h)

theorem pending_count (h : ℕ) (ps : List (Piece T N)) :
    ((ps.flatMap (Piece.pending (shortAtMost h))).length : ℝ) =
      tally (fun p : N × ℕ => if h < p.2 then 1 else 0) (slotSizes ps) := by
  induction ps with
  | nil => simp [slotSizes]
  | cons p ps ih =>
    cases p with
    | literal t => simpa [Piece.pending, slotSizes] using ih
    | slot B w =>
      by_cases hz : w.length = 0
      · simpa [hz, shortAtMost, slotSizes, Piece.pending] using ih
      · by_cases hs : w.length ≤ h
        · simpa [hz, hs, shortAtMost, slotSizes, Piece.pending, not_lt.mpr hs] using ih
        · have hk : Piece.pending (shortAtMost h) (.slot B w) = [B] := by simp [Piece.pending, shortAtMost, hs]
          rw [List.flatMap_cons, hk, List.singleton_append, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
          simp [hz, slotSizes, Nat.lt_of_not_ge hs, add_comm]

private theorem displacement_bound (letter : T → Plane) (hletter : ∀ t, ‖letter t‖ ≤ 1)
    (word : List T) : ‖displacement letter word‖ ≤ word.length := by
  induction word with
  | nil => simp [displacement]
  | cons t w ih =>
    simp only [displacement, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    change ‖(w.map letter).sum‖ ≤ _ at ih
    exact (norm_add_le ..).trans (by linarith [hletter t])

/-- Adding back the returns strictly between the two thresholds costs at most
the sum of their actual lengths. Literal contributions cancel exactly. -/
theorem gap_difference (letter : T → Plane) (hletter : ∀ t, ‖letter t‖ ≤ 1)
    {h c : ℕ} (hc : h < c) (ps : List (Piece T N)) :
    ‖displacement letter (ps.flatMap (Piece.gap (shortBelow c))) -
      displacement letter (ps.flatMap (Piece.gap (shortAtMost h)))‖ ≤
      tally (fun p : N × ℕ => if h < p.2 ∧ p.2 < c then (p.2 : ℝ) else 0) (slotSizes ps) := by
  induction ps with
  | nil => simp [slotSizes]
  | cons p ps ih =>
    cases p with
    | literal t => simpa [Piece.gap, slotSizes, displacement, add_sub_add_left_eq_sub] using ih
    | slot B w =>
      by_cases hz : w.length = 0
      · have hc₀ : 0 < c := by omega
        simpa [hz, hc₀, Piece.gap, slotSizes, shortAtMost, shortBelow] using ih
      · by_cases hs : w.length ≤ h
        · have hsc : w.length < c := hs.trans_lt hc
          simpa [hz, hs, hsc, shortAtMost, shortBelow, not_lt.mpr hs, slotSizes, Piece.gap] using ih
        · by_cases hsc : w.length < c
          · simp only [List.flatMap_cons, Piece.gap, shortBelow, shortAtMost, hsc, hs, decide_true,
              decide_false, Bool.false_eq_true, ↓reduceIte, List.nil_append, displacement_append,
              slotSizes, hz, tally_cons, Nat.lt_of_not_ge hs, and_self, add_sub_assoc]
            exact (norm_add_le ..).trans (add_le_add (displacement_bound letter hletter w) ih)
          · simpa [hz, hs, hsc, shortAtMost, shortBelow, slotSizes, Piece.gap] using ih

/-- All data refer to the same occurrence and the same word. The multiset
identity is the interface between the grammatical list and grid indices. -/
structure Frame [Fintype N] (G : Grammar N F T) (start : N) (initial : List F) (g : GridWord) where
  root : N
  top : F
  suffix : List F
  pieces : List (Piece T N)
  valid : ∀ p ∈ pieces, Piece.Valid G suffix p
  upper : Above G root [top] (pieces.map Piece.symbol)
  leftContext : List T
  rightContext : List T
  witness : List T
  context : Context G start initial root (top :: suffix) leftContext rightContext
  witness_ok : Derives G root (top :: suffix) witness
  returns : N → GridReturns g 0
  slot_sizes : slotSizes pieces = ∑ B, (returns B).index.val.map
    (fun i => (B, (returns B).last i - (returns B).first i))

namespace Frame

variable [Fintype N] {G : Grammar N F T} {start : N} {initial : List F} {g : GridWord}
    (U : Frame G start initial g)

theorem sum_slots (stat : N × ℕ → ℝ) : tally stat (slotSizes U.pieces) =
    ∑ B, ∑ i ∈ (U.returns B).index, stat (B, (U.returns B).last i - (U.returns B).first i) := by
  rw [U.slot_sizes, map_sum]
  apply Finset.sum_congr rfl
  intro B _
  rw [tally_apply, Multiset.map_map]
  rfl

end Frame

/-- Simultaneously stabilize the growth class of every label along an arbitrary
sequence. The classification needs only finitely many labels. -/
theorem classify_finitely_many [Fintype N] (d : ℕ → N → ℝ) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ ∀ B,
      (∃ M, ∀ n, d (k n) B ≤ M) ∨ Tendsto (fun n => d (k n) B) atTop atTop := by
  classical
  suffices H : ∀ s : Finset N, ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ ∀ B ∈ s,
      (∃ M, ∀ n, d (k n) B ≤ M) ∨ Tendsto (fun n => d (k n) B) atTop atTop by
    obtain ⟨k, hk, h⟩ := H Finset.univ
    exact ⟨k, hk, fun B => h B (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨id, tendsto_id, by simp⟩
  | @insert B s _ ih =>
    obtain ⟨k, hk, old⟩ := ih
    by_cases hg : Tendsto (fun n => d (k n) B) atTop atTop
    · exact ⟨k, hk, fun b hb => (Finset.mem_insert.mp hb).elim (fun he => he ▸ Or.inr hg) (old b)⟩
    · rw [Filter.tendsto_atTop] at hg
      obtain ⟨M, hM⟩ := not_forall.mp hg
      obtain ⟨j, hj, hbound⟩ := Filter.exists_seq_forall_of_frequently (Filter.not_eventually.mp hM)
      refine ⟨k ∘ j, hk.comp hj, ?_⟩
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact Or.inl ⟨M, fun n => (lt_of_not_ge (hbound n)).le⟩
      · rcases old b hb with ⟨L, hL⟩ | hL
        · exact Or.inl ⟨L, fun n => hL (j n)⟩
        · exact Or.inr (hL.comp hj)

/-- Freeze *all* holes of length at most `h`. The finite set of realized
(root, top symbol, short-word profile) triples supplies one successful
representative occurrence per triple. The resulting constants need not be
uniform in `h`; they are uniform in the word and the node for this fixed `h`. -/
theorem uniform_frozen_bound [Fintype N] [Finite F] [Finite T]
    {G : Grammar N F T} {start : N} {initial : List F} {g : ℕ → GridWord}
    (U : (n : ℕ) → Frame G start initial (g n)) (letter : T → Plane)
    (sound : ∀ w, Derives G start initial w → displacement letter w = 0) (h : ℕ) :
    ∃ A M : ℝ, 0 ≤ A ∧ 0 ≤ M ∧ ∀ n,
      ‖displacement letter ((U n).pieces.flatMap (Piece.gap (shortAtMost h)))‖ ≤
        A + (((U n).pieces.flatMap (Piece.pending (shortAtMost h))).length : ℝ) * M := by
  classical
  let code (n : ℕ) := ((U n).root, (U n).top, profile G h (U n).suffix)
  let rep (c : Set.range code) : ℕ := c.property.choose
  have rep_eq (c : Set.range code) : code (rep c) = c.val := c.property.choose_spec
  let rootSize (c : Set.range code) := ‖displacement letter (U (rep c)).witness‖
  let slotSize (v : Set.range code × N) := ‖displacement letter (canonicalWord G (U (rep v.1)).suffix v.2)‖
  obtain ⟨A, hA⟩ := (Set.finite_range rootSize).bddAbove
  obtain ⟨M, hM⟩ := (Set.finite_range slotSize).bddAbove
  refine ⟨max A 0, max M 0, le_max_right _ _, le_max_right _ _, ?_⟩
  intro n
  let c : Set.range code := ⟨code n, n, rfl⟩
  let j := rep c
  have he : code j = code n := rep_eq c
  have ha : (U j).root = (U n).root := congrArg Prod.fst he
  have hf : (U j).top = (U n).top := congrArg (fun x => x.2.1) he
  have hp : profile G h (U n).suffix = profile G h (U j).suffix := (congrArg (fun x => x.2.2) he).symm
  have hctx : Context G start initial (U n).root ((U n).top :: (U j).suffix)
      (U j).leftContext (U j).rightContext := by simpa only [ha, hf] using (U j).context
  have hw : Derives G (U n).root ((U n).top :: (U j).suffix) (U j).witness := by
    simpa only [ha, hf] using (U j).witness_ok
  have hs (B : N) : ‖displacement letter (canonicalWord G (U j).suffix B)‖ ≤ max M 0 :=
    (hM (Set.mem_range_self (i := (c,B)))).trans (le_max_left _ _)
  have H := gap_bound_of_profile letter (shortAtMost h) (U n).pieces hp (U n).valid
    (fun _ _ _ hkeep => by simpa only [shortAtMost, decide_eq_true_eq] using hkeep)
    (U n).upper hctx sound hw _ hs
  have hwBound : ‖displacement letter (U j).witness‖ ≤ max A 0 :=
    (hA (Set.mem_range_self (i := c))).trans (le_max_left _ _)
  exact H.trans (add_le_add hwBound le_rfl)

/-- Normalized count of holes beyond the frozen threshold, for one label. -/
noncomputable def pendingFraction {g : GridWord} {c : ℕ} (r : GridReturns g c) (h : ℕ) : ℝ :=
  ((r.index.filter (fun i => h < r.last i-r.first i)).card : ℝ) / g.size

/-- Parameter mass added by the moving threshold after freezing at `h`. -/
noncomputable def restoredMass {g : GridWord} {c : ℕ} (r : GridReturns g c) (h cutoff : ℕ) : ℝ :=
  ∑ i ∈ r.index.filter (fun i => h < r.last i - r.first i ∧ r.last i - r.first i < cutoff), r.width i

private theorem width_nonneg {g : GridWord} {c : ℕ} (r : GridReturns g c) {i : ℕ} (hi : i ∈ r.index) :
    0 ≤ r.width i := (div_nonneg (norm_nonneg _) g.size_pos.le).trans (r.norm_le_width hi)

/-- At most one arc of a label can have length greater than one half. This is
also the exceptional almost-full arc in the bounded-displacement case. -/
theorem at_most_one_large {g : GridWord} {c : ℕ} (r : GridReturns g c) {s : Finset ℕ}
    (hsub : s ⊆ r.index) (hlong : ∀ i ∈ s, 1/2 < r.width i) : s.card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro i hi j hj
  by_contra hne
  have hpair : ({i,j} : Finset ℕ) ⊆ r.index := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact hsub hi
    · exact (Finset.mem_singleton.mp hk) ▸ hsub hj
  have hu := Finset.sum_le_sum_of_subset_of_nonneg hpair (fun k hk _ => width_nonneg r hk)
  have h := hu.trans r.total_width
  simp only [Finset.sum_insert (by simpa using hne : i ∉ ({j} : Finset ℕ)), Finset.sum_singleton] at h
  linarith [hlong i hi, hlong j hj]

/-- Unbounded displacement makes even the count of all positive returns
negligible compared with the word length. -/
theorem divergent_pending {g : ℕ → GridWord} (r : ∀ n, GridReturns (g n) 0) (h : ℕ)
    (hd : Tendsto (fun n => ‖(r n).vector‖) atTop atTop) :
    Tendsto (fun n => pendingFraction (r n) h) atTop (𝓝 0) := by
  have hpos := hd.eventually (eventually_gt_atTop (0:ℝ))
  apply squeeze_zero' (Eventually.of_forall fun n => div_nonneg (Nat.cast_nonneg _) (g n).size_pos.le)
    (hpos.mono ?_) (tendsto_inv_atTop_zero.comp hd)
  intro n hn
  let s := (r n).index.filter (fun i => h < (r n).last i - (r n).first i)
  have hsub : s ⊆ (r n).index := Finset.filter_subset ..
  have hsum := Finset.sum_le_sum (s := s) (fun i hi => (r n).norm_le_width (hsub hi))
  have htot := (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ => width_nonneg _ hi)).trans (r n).total_width
  have hcard : (s.card : ℝ) * (‖(r n).vector‖ / (g n).size) ≤ 1 := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using hsum.trans htot
  change (s.card : ℝ) / (g n).size ≤ ‖(r n).vector‖⁻¹
  rw [← one_div, le_div_iff₀ hn]
  convert hcard using 1
  ring

private theorem bounded_short_length {g : GridWord} {c : ℕ} (r : GridReturns g c)
    {curve : ℝ → ℝ} (hr : ∀ t ∈ Icc 0 1, 1 ≤ curve t) {α C M : ℝ} (hα : 0 < α)
    (fits : g.Fits (radial (2*Real.pi) curve) α C) (hM : ‖r.vector‖ ≤ M)
    {h : ℕ} (hH : (M+2*C)/(2*α) ≤ h) {i : ℕ} (hi : i ∈ r.index) (hw : r.width i ≤ 1/2) :
    r.last i-r.first i ≤ h := by
  have he := r.short_letters_bound hr hα fits hi hw
  have hscale : 0 < 2*α := by positivity
  have hL : (((r.last i-r.first i : ℕ) : ℝ)) ≤ (M+2*C)/(2*α) :=
    (le_div_iff₀ hscale).mpr (by linarith)
  exact Nat.cast_le.mp (hL.trans hH)

private theorem bounded_pending {g : ℕ → GridWord} (r : ∀ n, GridReturns (g n) 0) (h : ℕ)
    (hN : Tendsto (fun n => ((g n).size : ℝ)) atTop atTop)
    (hshort : ∀ n, ∀ i ∈ (r n).index, (r n).width i ≤ 1/2 → (r n).last i-(r n).first i ≤ h) :
    Tendsto (fun n => pendingFraction (r n) h) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun n => div_nonneg (Nat.cast_nonneg _) (g n).size_pos.le)
    (Eventually.of_forall ?_) (hN.const_div_atTop 1)
  intro n
  apply div_le_div_of_nonneg_right _ (g n).size_pos.le
  let s := (r n).index.filter (fun i => h < (r n).last i - (r n).first i)
  have hcard : s.card ≤ 1 := by
    apply at_most_one_large (r n) (s := s) (Finset.filter_subset ..)
    intro i hi
    obtain ⟨hi, hh⟩ := Finset.mem_filter.mp hi
    exact lt_of_not_ge (fun hw => hh.not_ge (hshort n i hi hw))
  exact_mod_cast hcard

private theorem bounded_restore {g : ℕ → GridWord} (r : ∀ n, GridReturns (g n) 0) (h : ℕ)
    (cutoff : ℕ → ℕ) (hc : Tendsto (fun n => (cutoff n : ℝ)/(g n).size) atTop (𝓝 0))
    (hshort : ∀ n, ∀ i ∈ (r n).index, (r n).width i ≤ 1/2 → (r n).last i-(r n).first i ≤ h) :
    Tendsto (fun n => restoredMass (r n) h (cutoff n)) atTop (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [hc.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)] with n hn
  symm
  apply Finset.sum_eq_zero
  intro i hi
  obtain ⟨hi, hgt, hlt⟩ := Finset.mem_filter.mp hi
  have hw : (r n).width i ≤ 1/2 := ((r n).width_eq hi).le.trans <|
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hlt.le) (g n).size_pos.le).trans hn.le
  exact (hgt.not_ge (hshort n i hi hw)).elim

/-- Restore all returns between the fixed and moving cutoffs. If such a return
exists, its word length itself bounds the common normalized displacement.
No assumption that the normalized displacement converges along the original
sequence is needed. -/
theorem divergent_restore {g : ℕ → GridWord} (r : ∀ n, GridReturns (g n) 0) (h : ℕ)
    (cutoff : ℕ → ℕ) (hc : Tendsto (fun n => (cutoff n : ℝ)/(g n).size) atTop (𝓝 0))
    {curve : ℝ → ℝ} (pieces : AffinePieces 1 curve) (hr : ∀ t ∈ Icc 0 1, 1 ≤ curve t)
    {K α C : ℝ} (hα : 0 < α) (hC : 0 ≤ C)
    (lip : ∀ a ∈ Icc 0 1, ∀ b ∈ Icc 0 1, a ≤ b →
      ‖radial (2*Real.pi) curve b - radial (2*Real.pi) curve a‖ ≤ K*(b-a))
    (fits : ∀ n, (g n).Fits (radial (2*Real.pi) curve) α C)
    (hd : Tendsto (fun n => ‖(r n).vector‖) atTop atTop) :
    Tendsto (fun n => restoredMass (r n) h (cutoff n)) atTop (𝓝 0) := by
  classical
  let chosen (n : ℕ) := (r n).index.filter (fun i => h < (r n).last i-(r n).first i ∧
    (r n).last i-(r n).first i < cutoff n)
  apply Filter.tendsto_of_subseq_tendsto
  intro k hk
  by_cases hf : ∃ᶠ n in atTop, (chosen (k n)).Nonempty
  · obtain ⟨j, hj, hne⟩ := Filter.exists_seq_forall_of_frequently hf
    let a := k ∘ j
    have ha : Tendsto a atTop atTop := hk.comp hj
    have hlim (n : ℕ) (i : ℕ) (hi : i ∈ chosen n) : (r n).width i ≤ (cutoff n : ℝ)/(g n).size := by
      have he := Finset.mem_filter.mp hi
      rw [(r n).width_eq he.1]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr he.2.2.le) (g n).size_pos.le
    have hu : Tendsto (fun n => (r (a n)).row.normalizedNorm) atTop (𝓝 0) := by
      apply squeeze_zero' (Eventually.of_forall fun n => (r (a n)).row.normalized_range.1)
        (Eventually.of_forall ?_) (hc.comp ha)
      intro n
      obtain ⟨i, hi⟩ := hne n
      exact ((r (a n)).norm_le_width (Finset.mem_filter.mp hi).1).trans (hlim _ _ hi)
    have hsmall := grid_intermediate_returns g r pieces hr hα hC lip fits a (hd.comp ha) hu
    refine ⟨j, squeeze_zero' (Eventually.of_forall ?_) ?_ hsmall⟩
    · intro n
      exact Finset.sum_nonneg fun i hi => width_nonneg _ (Finset.mem_filter.mp hi).1
    · filter_upwards [(hc.comp ha).eventually_lt_const (by norm_num : (0:ℝ) < 1/2)] with n hn
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro i hi
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1, (hlim (a n) i hi).trans hn.le⟩
      · exact fun i hi _ => width_nonneg _ (Finset.mem_filter.mp hi).1
  · refine ⟨id, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [Filter.not_frequently.mp hf] with n hn
    change 0 = ∑ i ∈ chosen (k n), (r (k n)).width i
    simp [Finset.not_nonempty_iff_eq_empty.mp hn]

namespace Frame

variable [Fintype N] {G : Grammar N F T} {start : N} {initial : List F} {g : GridWord}
    (U : Frame G start initial g)

theorem pending_div_size_eq_sum_pendingFraction (h : ℕ) :
    (((U.pieces.flatMap (Piece.pending (shortAtMost h))).length : ℝ)/g.size) =
      ∑ B, pendingFraction (U.returns B) h := by
  rw [pending_count, U.sum_slots, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro B _
  unfold pendingFraction
  congr 1
  rw [← Finset.sum_filter]
  simp

theorem normalized_difference (letter : T → Plane) (hletter : ∀ t, ‖letter t‖ ≤ 1)
    {h c : ℕ} (hc : h < c) :
    ‖displacement letter (U.pieces.flatMap (Piece.gap (shortBelow c))) -
      displacement letter (U.pieces.flatMap (Piece.gap (shortAtMost h)))‖ / g.size ≤
      ∑ B, restoredMass (U.returns B) h c := by
  apply (div_le_div_of_nonneg_right (gap_difference letter hletter hc U.pieces) g.size_pos.le).trans_eq
  rw [U.sum_slots, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro B _
  unfold restoredMass
  rw [← Finset.sum_filter, Finset.sum_div]
  exact Finset.sum_congr rfl fun i hi => ((U.returns B).width_eq (Finset.mem_filter.mp hi).1).symm

end Frame

/-- One fixed radial curve, one word and one cutoff for each index. None of its
constants depend on a node or the sequence of nodes chosen later. -/
structure RadialWords where
  grid : ℕ → GridWord
  cutoff : ℕ → ℕ
  grow : Tendsto (fun n => ((grid n).size : ℝ)) atTop atTop
  cut_grow : Tendsto (fun n => (cutoff n : ℝ)) atTop atTop
  cut_fraction : Tendsto (fun n => (cutoff n : ℝ) / (grid n).size) atTop (𝓝 0)
  radius : ℝ → ℝ
  pieces : AffinePieces 1 radius
  positive : ∀ t ∈ Icc 0 1, 1 ≤ radius t
  lipBound : ℝ
  scale : ℝ
  error : ℝ
  scale_pos : 0 < scale
  error_nonneg : 0 ≤ error
  lip : ∀ a ∈ Icc 0 1, ∀ b ∈ Icc 0 1, a ≤ b →
    ‖radial (2*Real.pi) radius b - radial (2*Real.pi) radius a‖ ≤ lipBound*(b-a)
  fits : ∀ n, (grid n).Fits (radial (2*Real.pi) radius) scale error

noncomputable def RadialWords.reindex (A : RadialWords) (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) :
    RadialWords :=
  { A with grid := A.grid ∘ k, cutoff := A.cutoff ∘ k,
           grow := A.grow.comp hk, cut_grow := A.cut_grow.comp hk, cut_fraction := A.cut_fraction.comp hk,
           fits := fun n => A.fits (k n) }

/-- The actual residual lattice displacement at an arbitrary sequence of
successful one-frame occurrences is `o(N)`. There is no depth parameter.
The freezing threshold is chosen *after* classifying the finitely many labels
on a bad subsequence and *before* invoking the finite-profile replay bound. -/
theorem frame_gap_tends_zero [Fintype N] [Finite F] [Finite T]
    {G : Grammar N F T} {start : N} {initial : List F}
    (A : RadialWords) (U : (n : ℕ) → Frame G start initial (A.grid n))
    (letter : T → Plane) (hletter : ∀ t, ‖letter t‖ ≤ 1)
    (sound : ∀ w, Derives G start initial w → displacement letter w = 0) :
    Tendsto (fun n => ‖displacement letter ((U n).pieces.flatMap (Piece.gap (shortBelow (A.cutoff n))))‖
      / (A.grid n).size) atTop (𝓝 0) := by
  classical
  apply Filter.tendsto_of_subseq_tendsto
  intro i hi
  obtain ⟨k, hk, hclass⟩ := classify_finitely_many (fun j B => ‖((U (i j)).returns B).vector‖)
  let j := i ∘ k
  have hj : Tendsto j atTop atTop := hi.comp hk
  let r (B : N) (n : ℕ) := (U (j n)).returns B
  have hex (B : N) : ∃ m : ℝ, (∀ n, ‖(r B n).vector‖ ≤ m) ∨ Tendsto (fun n => ‖(r B n).vector‖) atTop atTop := by
    rcases hclass B with ⟨M, hM⟩ | hd
    · exact ⟨M, Or.inl hM⟩
    · exact ⟨0, Or.inr hd⟩
  choose bound hbound using hex
  obtain ⟨M,hM⟩ := (Set.finite_range bound).bddAbove
  let H := ⌈(M+2*A.error)/(2*A.scale)⌉₊
  have hH : (M+2*A.error)/(2*A.scale) ≤ (H:ℝ) := Nat.le_ceil _
  have hN : Tendsto (fun n => ((A.grid (j n)).size : ℝ)) atTop atTop := A.grow.comp hj
  have hc : Tendsto (fun n => (A.cutoff (j n) : ℝ)/(A.grid (j n)).size) atTop (𝓝 0) := A.cut_fraction.comp hj
  have labelLimits (B : N) : Tendsto (fun n => pendingFraction (r B n) H) atTop (𝓝 0) ∧
      Tendsto (fun n => restoredMass (r B n) H (A.cutoff (j n))) atTop (𝓝 0) := by
    rcases hbound B with hsmall | hd
    · have hh (n t : ℕ) (ht : t ∈ (r B n).index) := bounded_short_length (r B n) A.positive A.scale_pos (A.fits (j n))
          ((hsmall n).trans (hM (Set.mem_range_self (i := B)))) hH ht
      exact ⟨bounded_pending (r B) H hN hh, bounded_restore (r B) H _ hc hh⟩
    · exact ⟨divergent_pending _ _ hd,
        divergent_restore _ _ _ hc A.pieces A.positive A.scale_pos A.error_nonneg A.lip (fun n => A.fits _) hd⟩
  have hpending : Tendsto (fun n => (((U (j n)).pieces.flatMap (Piece.pending (shortAtMost H))).length : ℝ)
      / (A.grid (j n)).size) atTop (𝓝 0) := by
    simp_rw [Frame.pending_div_size_eq_sum_pendingFraction]
    simpa using tendsto_finsetSum Finset.univ (fun B _ => (labelLimits B).1)
  have hrest : Tendsto (fun n => ∑ B, restoredMass (r B n) H (A.cutoff (j n))) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun B _ => (labelLimits B).2)
  obtain ⟨a, m, _, _, hreplay⟩ := uniform_frozen_bound (fun n => U (j n)) letter sound H
  let frozen n := displacement letter ((U (j n)).pieces.flatMap (Piece.gap (shortAtMost H)))
  let actual n := displacement letter ((U (j n)).pieces.flatMap (Piece.gap (shortBelow (A.cutoff (j n)))))
  have hfrozen : Tendsto (fun n => ‖frozen n‖ / (A.grid (j n)).size) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun n => div_nonneg (norm_nonneg _) (A.grid _).size_pos.le)
      (Eventually.of_forall ?_) (by simpa only [zero_mul, add_zero] using (hN.const_div_atTop a).add (hpending.mul_const m))
    intro n
    have he := div_le_div_of_nonneg_right (hreplay n) (A.grid (j n)).size_pos.le
    convert he using 1
    ring
  have hevent := (A.cut_grow.comp hj).eventually (eventually_gt_atTop (H : ℝ))
  refine ⟨k, squeeze_zero' (Eventually.of_forall fun n => div_nonneg (norm_nonneg _) (A.grid _).size_pos.le)
    (hevent.mono ?_) (by simpa using hrest.add hfrozen)⟩
  intro n hn
  have hlt : H < A.cutoff (j n) := Nat.cast_lt.mp hn
  have hR := (U (j n)).normalized_difference letter hletter hlt
  have hnorm : ‖actual n‖ ≤ ‖actual n-frozen n‖ + ‖frozen n‖ := by simpa using norm_add_le (actual n-frozen n) (frozen n)
  change ‖actual n‖ / _ ≤ _
  exact (div_le_div_of_nonneg_right hnorm (A.grid _).size_pos.le).trans
    (by rw [add_div]; exact add_le_add hR le_rfl)

/-- No frame is popped at the empty-stack base. All yields from its nonterminal
have one displacement when a successful outside context exists. -/
structure Base (G : Grammar N F T) (start : N) (initial : List F) where
  root : N
  leftContext : List T
  rightContext : List T
  context : Context G start initial root [] leftContext rightContext
  word : List T
  derives : Derives G root [] word

inductive Observation [Fintype N] (G : Grammar N F T) (start : N) (initial : List F) (g : GridWord)
  | base (data : Base G start initial)
  | frame (data : Frame G start initial g)

def Observation.residual [Fintype N] {G : Grammar N F T} {start : N} {initial : List F} {g : GridWord}
    (cutoff : ℕ) : Observation G start initial g → List T
  | .base data => data.word
  | .frame data => data.pieces.flatMap (Piece.gap (shortBelow cutoff))

private theorem base_bounds [Finite N] {G : Grammar N F T} {start : N} {initial : List F}
    (letter : T → Plane) (sound : ∀ w, Derives G start initial w → displacement letter w = 0) :
    ∃ C : ℝ, ∀ b : Base G start initial, ‖displacement letter b.word‖ ≤ C := by
  let size := fun B => ‖displacement letter (canonicalWord G [] B)‖
  obtain ⟨M, hM⟩ := (Set.finite_range size).bddAbove
  refine ⟨M, fun b => ?_⟩
  have he := b.context.equal_displacement letter sound b.derives (canonicalWord_valid ⟨_, b.derives⟩)
  rw [he]
  exact hM (Set.mem_range_self (i := b.root))

theorem observed_gap_tends_zero [Fintype N] [Finite F] [Finite T]
    {G : Grammar N F T} {start : N} {initial : List F}
    (A : RadialWords) (U : (n : ℕ) → Observation G start initial (A.grid n))
    (letter : T → Plane) (hletter : ∀ t, ‖letter t‖ ≤ 1)
    (sound : ∀ w, Derives G start initial w → displacement letter w = 0) :
    Tendsto (fun n => ‖displacement letter ((U n).residual (A.cutoff n))‖ / (A.grid n).size) atTop (𝓝 0) := by
  classical
  apply Filter.tendsto_of_subseq_tendsto
  intro k hk
  by_cases hf : ∃ᶠ n in atTop, ∃ v, U (k n) = .frame v
  · obtain ⟨j, hj, hframes⟩ := Filter.exists_seq_forall_of_frequently hf
    choose v hv using hframes
    have h := frame_gap_tends_zero (A.reindex (k ∘ j) (hk.comp hj)) v letter hletter sound
    refine ⟨j, ?_⟩
    simpa only [hv, Observation.residual, RadialWords.reindex, Function.comp_apply] using h
  · have hfb : ∃ᶠ n in atTop, ∃ v, U (k n) = .base v := by
      apply Eventually.frequently
      filter_upwards [Filter.not_frequently.mp hf] with n hn
      cases he : U (k n) with
      | base b => exact ⟨b, rfl⟩
      | frame v => exact (hn ⟨v, he⟩).elim
    obtain ⟨j, hj, hb⟩ := Filter.exists_seq_forall_of_frequently hfb
    choose b hbase using hb
    obtain ⟨C, hC⟩ := base_bounds letter sound (initial := initial)
    refine ⟨j, squeeze_zero' (Eventually.of_forall fun n => div_nonneg (norm_nonneg _) (A.grid _).size_pos.le)
      (Eventually.of_forall ?_) ((A.grow.comp (hk.comp hj)).const_div_atTop C)⟩
    intro n
    rw [hbase n]
    exact div_le_div_of_nonneg_right (hC (b n)) (A.grid _).size_pos.le

/-- Uniformity over the whole finite cut tree follows by choosing a maximizing
node at each size. The grammar is fixed. The common displacement and the
multiplicities may change at every node. -/
theorem uniform_observed_gaps [Fintype N] [Finite F] [Finite T]
    {G : Grammar N F T} {start : N} {initial : List F}
    (A : RadialWords) {Node : ℕ → Type*} [∀ n, Fintype (Node n)] (root : ∀ n, Node n)
    (U : (n : ℕ) → Node n → Observation G start initial (A.grid n))
    (letter : T → Plane) (hletter : ∀ t, ‖letter t‖ ≤ 1)
    (sound : ∀ w, Derives G start initial w → displacement letter w = 0) :
    ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∀ n x,
      ‖displacement letter ((U n x).residual (A.cutoff n))‖ / (A.grid n).size ≤ η n := by
  classical
  let value (n : ℕ) (x : Node n) := ‖displacement letter ((U n x).residual (A.cutoff n))‖ / (A.grid n).size
  have hex (n : ℕ) : ∃ x : Node n, ∀ y, value n y ≤ value n x := by
    obtain ⟨x, _, hm⟩ := Finset.univ.exists_max_image (value n) ⟨root n, Finset.mem_univ _⟩
    exact ⟨x, fun y => hm y (Finset.mem_univ y)⟩
  choose x hx using hex
  exact ⟨fun n => value n (x n), observed_gap_tends_zero A (fun n => U n (x n)) letter hletter sound, hx⟩

#print axioms uniform_frozen_bound
#print axioms at_most_one_large
#print axioms divergent_restore
#print axioms frame_gap_tends_zero
#print axioms uniform_observed_gaps

end Marsh.ReturnGap

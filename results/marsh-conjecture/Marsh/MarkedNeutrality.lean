import Marsh.MarkedGap
import Marsh.GrammarCutTree

/-!
# Endpoint error at an arbitrary successful cut-tree node

The displacement of the retained subset on the true curve is its parent
chord minus the chords of all long first returns. This formula counts each
endpoint of the parent and each long return only once, independent of how
many short returns or elementary grammar steps occur in between.
-/
namespace Marsh.MarkedNeutrality

open Filter Set
open scoped Topology BigOperators
open Marsh.ReturnReplay Marsh.MarkedDerivation Marsh.ReturnRadial Marsh.ReturnGap Marsh.MarkedGap

universe u v w
variable {N : Type u} {F : Type v} {T : Type w} {G : Grammar N F T}

def longSlots (marks : List (Mark G)) (offset cutoff : ℕ) : List (ℕ × Packed G) :=
  (slotsAt marks offset).filter fun e => cutoff ≤ e.2.word.length

/-- Even a zero cutoff counts only positive returns. -/
theorem mul_length_longSlots_le (marks : List (Mark G)) (offset cutoff : ℕ) :
    max cutoff 1 * (longSlots marks offset cutoff).length ≤ (marks.flatMap Mark.word).length := by
  induction marks generalizing offset with
  | nil => simp [longSlots, slotsAt]
  | cons m rest ih =>
    cases m with
    | inl t =>
      have he := ih (offset+1)
      simpa only [longSlots, slotsAt, Mark.word, List.flatMap_cons, List.singleton_append, List.length_cons] using
        he.trans (Nat.le_succ _)
    | inr p =>
      by_cases hz : p.word = []
      · simpa [longSlots, slotsAt, Mark.word, hz] using ih offset
      · have he := ih (offset+p.word.length)
        by_cases hl : cutoff ≤ p.word.length
        · have hpos := List.length_pos_iff_ne_nil.mpr hz
          have hlb : max cutoff 1 ≤ p.word.length := max_le hl hpos
          simpa only [longSlots, slotsAt, hz, ↓reduceIte, List.filter_cons, hl, decide_true, ↓reduceDIte,
            List.length_cons, Nat.mul_add, Nat.mul_one, List.flatMap_cons, Mark.word, List.length_append, Nat.add_comm] using
            Nat.add_le_add he hlb
        · simpa [longSlots, slotsAt, hz, hl, Mark.word] using
            he.trans (Nat.le_add_left _ p.word.length)

/-- The literal/short-return mask plus every removed return recovers the exact
parent displacement. Empty returns contribute zero, including at cutoff zero. -/
theorem mask_plus_long (marks : List (Mark G)) (offset cutoff : ℕ) (letter : T → Plane) :
    displacement letter ((marks.map Mark.record).flatMap (Piece.gap (shortBelow cutoff))) +
      ((longSlots marks offset cutoff).map (fun e => displacement letter e.2.word)).sum =
      displacement letter (marks.flatMap Mark.word) := by
  induction marks generalizing offset with
  | nil => simp [longSlots, slotsAt, displacement]
  | cons m rest ih =>
    cases m with
    | inl t =>
      simpa [longSlots, slotsAt, Mark.record, Mark.word, Piece.gap, displacement, add_assoc] using
        congrArg (letter t + ·) (ih (offset+1))
    | inr p =>
      by_cases hz : p.word = []
      · by_cases hc : 0 < cutoff <;>
          simpa [longSlots, slotsAt, Mark.record, Mark.word, Piece.gap, shortBelow, hz, hc] using ih offset
      · by_cases hl : cutoff ≤ p.word.length
        · simpa [longSlots, slotsAt, Mark.record, Mark.word, Piece.gap, shortBelow, hz, hl, not_lt.mpr hl,
            add_left_comm, add_comm, add_assoc] using congrArg (displacement letter p.word + ·) (ih (offset+p.word.length))
        · simpa [longSlots, slotsAt, Mark.record, Mark.word, Piece.gap, shortBelow, hz, hl, lt_of_not_ge hl,
            add_assoc] using congrArg (displacement letter p.word + ·) (ih (offset+p.word.length))

/-- A true chord for a linear word factor of the given letter length. -/
noncomputable def segment (g : GridWord) (γ : ℝ → Plane) (first len : ℕ) : Plane :=
  γ (g.time (first+len)) - γ (g.time first)

namespace Occurrence

variable {start : N} {initial : List F} {g : GridWord} {letter : T → Plane}
    (O : Marsh.MarkedGap.Occurrence G start initial g letter)

noncomputable def curveResidual (γ : ℝ → Plane) (cutoff : ℕ) : Plane :=
  segment g γ O.left.length O.word.length -
    ((longSlots (O.tree.frontier 1) O.left.length cutoff).map (fun e => segment g γ e.1 e.2.word.length)).sum

theorem long_count (cutoff : ℕ) :
    max cutoff 1 * (longSlots (O.tree.frontier 1) O.left.length cutoff).length ≤ g.size := by
  have h := mul_length_longSlots_le (O.tree.frontier 1) O.left.length cutoff
  rw [O.tree.spells] at h
  have hlen := O.read.length
  simp only [List.length_append] at hlen
  omega

private theorem list_bound {ι : Type*} (l : List ι) (z : ι → Plane) {E : ℝ}
    (h : ∀ a ∈ l, ‖z a‖ ≤ E) : ‖(l.map z).sum‖ ≤ (l.length:ℝ)*E := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have htail := ih (fun i hi => h i (List.mem_cons_of_mem a hi))
    exact (norm_add_le ..).trans (by linarith [h a (List.mem_cons_self ..)])

private theorem sum_errors {ι : Type*} (l : List ι) (x y : ι → Plane) (s : ℝ) :
    s • (l.map x).sum - (l.map y).sum = (l.map (fun i => s • x i - y i)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, smul_add]; rw [← ih]; abel

/-- Two rounding-errors per long return and two at the endpoints of the
parent. This is the only conversion from lattice to true curve units. -/
theorem scaled_error {γ : ℝ → Plane} {α C : ℝ} (fits : g.Fits γ α C) (cutoff : ℕ) :
    ‖(α*g.size) • curveResidual O γ cutoff - displacement letter (O.residual cutoff)‖ ≤
      2*C*(1+((longSlots (O.tree.frontier 1) O.left.length cutoff).length : ℝ)) := by
  let slots := longSlots (O.tree.frontier 1) O.left.length cutoff
  let x (e : ℕ × Packed G) := segment g γ e.1 e.2.word.length
  let y (e : ℕ × Packed G) := displacement letter e.2.word
  let s := α * g.size
  let parent := segment g γ O.left.length O.word.length
  have hfull := O.read.factor O.left O.word O.right rfl
  have heParent : ‖s • parent - displacement letter O.word‖ ≤ 2*C := by
    rw [← hfull.2]
    exact g.chord_error fits (by omega) hfull.1
  have heSlots := list_bound slots (fun e => s • x e - y e) (E := 2*C) (by
    intro e he
    obtain ⟨_, hbound, hval⟩ := O.slot_reads (p := e.2) (j := e.1) (List.mem_filter.mp he).1
    change ‖s • segment g γ e.1 e.2.word.length - displacement letter e.2.word‖ ≤ _
    rw [← hval]
    exact g.chord_error fits (by omega) hbound)
  have hid := mask_plus_long (O.tree.frontier 1) O.left.length cutoff letter
  rw [O.tree.spells] at hid
  change displacement letter (O.residual cutoff) + (slots.map y).sum = displacement letter O.word at hid
  have hd : s • curveResidual O γ cutoff - displacement letter (O.residual cutoff) =
      (s • parent-displacement letter O.word) - (slots.map (fun e => s • x e-y e)).sum := by
    change s • (parent-(slots.map x).sum) - _ = _
    rw [smul_sub, ← sum_errors, ← hid]
    abel
  change ‖s • curveResidual O γ cutoff - _‖ ≤ _
  rw [hd]
  exact (norm_sub_le ..).trans (by change _ ≤ 2*C*(1+(slots.length:ℝ)); linarith)

/-- Opposite ends of a long return contribute at most `2C`, independently of
its length. The aggregate error after rescaling is bounded by `2C(1/N+1/h)`
for positive cutoffs. -/
theorem curve_bound {γ : ℝ → Plane} {α C η : ℝ} (hα : 0 < α) (hC : 0 ≤ C)
    (fits : g.Fits γ α C) (cutoff : ℕ) (hdisp : ‖displacement letter (O.residual cutoff)‖/g.size ≤ η) :
    ‖curveResidual O γ cutoff‖ ≤
      (2*C*(1/(g.size:ℝ) + 1/(max cutoff 1:ℕ)) + η)/α := by
  let m := (longSlots (O.tree.frontier 1) O.left.length cutoff).length
  let H := max cutoff 1
  have hH : 0 < (H : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_right ..))
  have hcount : (H:ℝ) * (m:ℝ) ≤ (g.size:ℝ) := by exact_mod_cast long_count O cutoff
  have hfrac : (m:ℝ)/g.size ≤ 1/H := (div_le_div_iff₀ g.size_pos hH).mpr (by nlinarith)
  let Z := curveResidual O γ cutoff
  let F := displacement letter (O.residual cutoff)
  let s := α*g.size
  have hupper : s*‖Z‖ ≤ 2*C*(1+(m:ℝ)) + ‖F‖ := by
    have ht := norm_add_le (s • Z - F) F
    rw [sub_add_cancel, norm_smul_of_nonneg (mul_pos hα g.size_pos).le] at ht
    exact ht.trans (add_le_add (scaled_error O fits cutoff) le_rfl)
  have hmain : α*‖Z‖ ≤ 2*C*(1/(g.size:ℝ)+(m:ℝ)/g.size)+‖F‖/g.size := by
    calc
      α*‖Z‖ = (s * ‖Z‖)/g.size := by dsimp [s]; field_simp [g.size_pos.ne']
      _ ≤ (2*C*(1+(m:ℝ))+‖F‖)/g.size := div_le_div_of_nonneg_right hupper g.size_pos.le
      _ = _ := by ring
  apply (le_div_iff₀ hα).mpr
  rw [mul_comm]
  apply hmain.trans
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hfrac) (by positivity)) hdisp

end Occurrence

open Marsh.ConcreteSupports

/-- The existing concrete support, given its finite set of integer positions. -/
noncomputable def supportFinset (p : Located G) (cutoff : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico p.1 (p.1+p.2.word.length)).filter (fun i => i ∈ support p cutoff)

@[simp] theorem mem_supportFinset {p : Located G} {cutoff i : ℕ} : i ∈ supportFinset p cutoff ↔ i ∈ support p cutoff := by
  classical
  simp only [supportFinset, Finset.mem_filter, Finset.mem_Ico]
  exact ⟨And.right, fun h => ⟨h.1, h⟩⟩

noncomputable def edge (g : GridWord) (γ : ℝ → Plane) (i : ℕ) : Plane := γ (g.time (i+1))-γ (g.time i)

theorem edge_sum (g : GridWord) (γ : ℝ → Plane) (first len : ℕ) :
    ∑ i ∈ Finset.Ico first (first+len), edge g γ i = segment g γ first len := by
  unfold edge segment
  rw [Finset.sum_Ico_eq_sub _ (Nat.le_add_right _ _), Finset.sum_range_sub (fun k : ℕ => γ (g.time k)),
    Finset.sum_range_sub (fun k : ℕ => γ (g.time k))]
  abel

private noncomputable def excluding {α ι : Type*} (s : Finset α) (items : List ι) (b : ι → Finset α) : Finset α := by
  classical
  exact s.filter (fun i => ∀ e ∈ items, i ∉ b e)

private theorem sum_pieces {α ι V : Type*} [DecidableEq α] [AddCommMonoid V]
    (s : Finset α) (items : List ι) (b : ι → Finset α) (w : α → V)
    (hsub : ∀ e ∈ items, b e ⊆ s) (hdis : items.Pairwise fun e f => Disjoint (b e) (b f)) :
    (∑ i ∈ excluding s items b, w i) +
      (items.map (fun e => ∑ i ∈ b e, w i)).sum = ∑ i ∈ s, w i := by
  classical
  induction items generalizing s with
  | nil => simp [excluding]
  | cons e rest ih =>
    obtain ⟨hD, hdis⟩ := List.pairwise_cons.mp hdis
    have hs (f : ι) (hf : f ∈ rest) : b f ⊆ s \ b e := by
      intro x hx
      exact Finset.mem_sdiff.mpr ⟨hsub f (List.mem_cons_of_mem _ hf) hx,
        fun he => Finset.disjoint_left.mp (hD f hf) he hx⟩
    have hrest := ih (s \ b e) hs hdis
    have heq : excluding s (e::rest) b = excluding (s \ b e) rest b := by
      ext i
      simp [excluding, and_assoc]
    rw [heq, List.map_cons, List.sum_cons, add_left_comm, hrest, add_comm]
    exact Finset.sum_sdiff (hsub e (List.mem_cons_self ..))

/-- Additive accounting on a retained support, for any weight on letter positions. -/
theorem support_partition {V : Type*} [AddCommMonoid V] (p : Located G) (cutoff : ℕ) (weight : ℕ → V) :
    (∑ i ∈ supportFinset p cutoff, weight i) +
      ((longSlots (p.2.tree.frontier 1) p.1 cutoff).map
        (fun e => ∑ i ∈ Finset.Ico e.1 (e.1+e.2.word.length), weight i)).sum =
      ∑ i ∈ Finset.Ico p.1 (p.1+p.2.word.length), weight i := by
  classical
  let s := Finset.Ico p.1 (p.1+p.2.word.length)
  let items := longSlots (p.2.tree.frontier 1) p.1 cutoff
  let b (e : Located G) := Finset.Ico e.1 (e.1+e.2.word.length)
  have hm (e : Located G) : e ∈ items ↔ e ∈ pieces p ∧ cutoff ≤ e.2.word.length := by
    simp [items, longSlots, pieces]
  have hsub (e : Located G) (he : e ∈ items) : b e ⊆ s := by
    intro i hi
    exact Finset.mem_Ico.mpr (body_inside ((hm _).mp he).1 (Finset.mem_Ico.mp hi))
  have hdis : items.Pairwise (fun e f => Disjoint (b e) (b f)) := by
    apply ((slots_ordered (p.2.tree.frontier 1) p.1).filter _).imp
    intro e f h
    apply Finset.disjoint_left.mpr
    intro i hie hif
    obtain ⟨he, he'⟩ := Finset.mem_Ico.mp hie
    obtain ⟨hf, hf'⟩ := Finset.mem_Ico.mp hif
    omega
  have hsup : supportFinset p cutoff = excluding s items b := by
    ext t
    simp only [mem_supportFinset, excluding, Finset.mem_filter, support, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hin, h⟩
      exact ⟨Finset.mem_Ico.mpr hin, fun e he hfin => h e ((hm e).mp he).1 ((hm e).mp he).2 (Finset.mem_Ico.mp hfin)⟩
    · rintro ⟨hin, h⟩
      exact ⟨Finset.mem_Ico.mp hin, fun e he hl hbody => h e ((hm e).mpr ⟨he, hl⟩) (Finset.mem_Ico.mpr hbody)⟩
  rw [hsup]
  exact sum_pieces s items b weight hsub hdis

/-- Sum of the actual unit-parameter edge chords on the concrete retained
support. It equals the signed parent-minus-returns formula exactly. -/
theorem support_edges_eq {start : N} {initial : List F} {g : GridWord} {letter : T → Plane}
    (O : Marsh.MarkedGap.Occurrence G start initial g letter) (γ : ℝ → Plane) (cutoff : ℕ) :
    ∑ i ∈ supportFinset (located O.left.length O.tree) cutoff, edge g γ i =
      Occurrence.curveResidual O γ cutoff := by
  classical
  let p := located O.left.length O.tree
  let s := Finset.Ico O.left.length (O.left.length+O.word.length)
  let items := longSlots (O.tree.frontier 1) O.left.length cutoff
  let b (e : Located G) := Finset.Ico e.1 (e.1+e.2.word.length)
  have hsum := support_partition p cutoff (edge g γ)
  change (∑ i ∈ supportFinset p cutoff, edge g γ i) + (items.map (fun e => ∑ i ∈ b e, edge g γ i)).sum = _ at hsum
  have he : ∀ e : Located G, ∑ i ∈ b e, edge g γ i = segment g γ e.1 e.2.word.length := fun e => edge_sum ..
  simp_rw [he] at hsum
  change _ + _ = ∑ i ∈ Finset.Ico _ _, edge g γ i at hsum
  rw [edge_sum] at hsum
  exact eq_sub_of_add_eq hsum

/-- The edge displacement of every near-full or small node is uniformly near
zero on the true curve, for all finite trees at once. -/
theorem uniform_true_neutrality [Fintype N] [Finite F] [Finite T] {start : N} {initial : List F}
    (A : RadialWords) (letter : T → Plane) (hletter : ∀ t, ‖letter t‖ ≤ 1)
    (sound : ∀ w, Derives G start initial w → displacement letter w = 0)
    {Node : ℕ → Type*} [∀ n, Fintype (Node n)] (root : ∀ n, Node n)
    (occ : (n : ℕ) → Node n → Marsh.MarkedGap.Occurrence G start initial (A.grid n) letter) :
    ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∀ n x,
      ‖∑ i ∈ supportFinset (located (occ n x).left.length (occ n x).tree) (A.cutoff n),
        edge (A.grid n) (Marsh.EqualChordMass.radial (2*Real.pi) A.radius) i‖ ≤ η n := by
  obtain ⟨err, herr, h⟩ := uniform_frontier_displacement A letter hletter sound root occ
  let H (n : ℕ) : ℝ := (max (A.cutoff n) 1 : ℕ)
  have hH : Tendsto H atTop atTop := tendsto_atTop_mono (fun n => Nat.cast_le.mpr (le_max_left ..)) A.cut_grow
  refine ⟨fun n => (2*A.error*(1/((A.grid n).size:ℝ) + 1/H n) + err n)/A.scale, ?_, ?_⟩
  · simpa using ((((A.grow.const_div_atTop 1).add (hH.const_div_atTop 1)).const_mul (2*A.error)).add herr).div_const A.scale
  · intro n x
    rw [support_edges_eq]
    exact Occurrence.curve_bound (occ n x) A.scale_pos A.error_nonneg (A.fits n) _ (h n x)

open Marsh.GrammarCutTree

theorem get_occurrence {start : N} {g : GridWord} {letter : T → Plane} {word : List T}
    (d : Tree G start [] word) (read : Reads g letter word) (i : Vertex d) :
    ∃ O : Marsh.MarkedGap.Occurrence G start [] g letter, located O.left.length O.tree = pos d i := by
  let p := pos d i
  have hm : p ∈ allAt d 0 := List.getElem_mem i.isLt
  obtain ⟨l,r,hoff,hword,context⟩ := context_of_occurrence d (Context.root (G := G) (start := start) (initial := [])) hm
  have he : word = l ++ p.2.word ++ r := by simpa [p] using hword
  let O : Marsh.MarkedGap.Occurrence G start [] g letter :=
    ⟨p.2.label, p.2.stack, p.2.word, p.2.tree, l, r, context, he ▸ read⟩
  refine ⟨O, ?_⟩
  change located l.length p.2.tree = p
  rw [← hoff]
  rfl

/-- Direct specialization to all vertices of the actual finite tree used for
sampling. Both the set of retained positions and the word's grid are the
ones used by `GrammarCutTree.concreteTree`. -/
theorem grammar_tree_neutrality [Fintype N] [Finite F] [Finite T] {start : N}
    (A : RadialWords) (letter : T → Plane) (hletter : ∀ t, ‖letter t‖ ≤ 1)
    (sound : ∀ w, Derives G start [] w → displacement letter w = 0)
    (word : ℕ → List T) (d : ∀ n, Tree G start [] (word n))
    (read : ∀ n, Reads (A.grid n) letter (word n)) :
    ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∀ n (i : Vertex (d n)),
      ‖∑ k ∈ kept (word n).length (support (pos (d n) i) (A.cutoff n)),
        edge (A.grid n) (Marsh.EqualChordMass.radial (2*Real.pi) A.radius) k‖ ≤ η n := by
  classical
  choose occ hpos using fun n i => get_occurrence (d n) (read n) i
  have hw (n : ℕ) : 0 < (word n).length := (read n).length ▸ (A.grid n).positive
  obtain ⟨η, hη, h⟩ := uniform_true_neutrality A letter hletter sound
    (fun n => (concreteTree (d n) (hw n) (A.cutoff n)).root) occ
  refine ⟨η, hη, fun n i => ?_⟩
  let o := occ n i
  have hb : o.left.length + o.word.length ≤ (word n).length :=
    (read n).length ▸ (o.read.factor _ _ _ rfl).1
  have he : kept (word n).length (support (pos (d n) i) (A.cutoff n)) =
      supportFinset (located o.left.length o.tree) (A.cutoff n) := by
    ext k
    rw [← hpos n i, mem_supportFinset]
    simp only [kept, Finset.mem_filter, Finset.mem_range]
    constructor
    · exact And.right
    · intro hk
      exact ⟨lt_of_lt_of_le hk.1.2 hb, hk⟩
  rw [he]
  exact h n i

#print axioms mul_length_longSlots_le
#print axioms mask_plus_long
#print axioms Occurrence.scaled_error
#print axioms support_edges_eq
#print axioms uniform_true_neutrality
#print axioms grammar_tree_neutrality

end Marsh.MarkedNeutrality

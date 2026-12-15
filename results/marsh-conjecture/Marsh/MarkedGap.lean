import Marsh.MarkedDerivation
import Marsh.ReturnGap

/-!
# The residual estimate for concrete successful subtrees

`Occurrence` stores a successful subtree, its actual left and right context,
and the grid that reads the full word. The first-return marks determine all
integer intervals below. Occurrence indices remain distinct when labels or
returned words agree, including adjacent intervals of the same length.
-/
namespace Marsh.MarkedGap

open Filter Set
open scoped Topology BigOperators
open Marsh.ReturnReplay Marsh.MarkedDerivation Marsh.ReturnRadial Marsh.ReturnGap

universe u v w
variable {N : Type u} {F : Type v} {T : Type w} {G : Grammar N F T}

/-- The grid points are the actual additive prefix displacements of this word. -/
structure Reads (g : GridWord) (letter : T → Plane) (word : List T) : Prop where
  length : word.length = g.size
  prefix_value : ∀ j ≤ g.size, g.point j = displacement letter (word.take j)

/-- Read the vector of a factor from its absolute endpoints, regardless of
its surrounding context or its number of other occurrences. -/
theorem Reads.factor {g : GridWord} {letter : T → Plane} {word : List T} (h : Reads g letter word)
    (left middle right : List T) (hw : word = left ++ middle ++ right) :
    left.length + middle.length ≤ g.size ∧
    g.point (left.length+middle.length) - g.point left.length = displacement letter middle := by
  have hlen := h.length
  rw [hw] at hlen
  simp only [List.length_append] at hlen
  have hbound : left.length + middle.length ≤ g.size := by omega
  refine ⟨hbound, ?_⟩
  rw [h.prefix_value _ hbound, h.prefix_value _ (by omega), hw, ← List.length_append, List.take_left,
    List.append_assoc, List.take_left, displacement_append]
  abel

/-- One ordered list of all positive-length occurrences at one frontier. -/
structure Table (g : GridWord) (N : Type u) where
  count : ℕ
  label : ℕ → N
  first : ℕ → ℕ
  span : ℕ → ℕ
  positive : ∀ i < count, 0 < span i
  within : ∀ i < count, first i + span i ≤ g.size
  order : ∀ i < count, ∀ j < count, i < j → first i + span i ≤ first j
  common : ∀ i < count, ∀ j < count, label i = label j →
    g.point (first i+span i)-g.point (first i) = g.point (first j+span j)-g.point (first j)

namespace Table

variable {g : GridWord} (P : Table g N)

noncomputable def indices (B : N) : Finset ℕ := by
  classical
  exact (Finset.range P.count).filter (fun i => P.label i = B)

theorem mem_indices {B : N} {i : ℕ} : i ∈ P.indices B ↔ i < P.count ∧ P.label i = B := by
  classical
  simp [indices]

private noncomputable def commonVector (B : N) : Plane :=
  if h : (P.indices B).Nonempty then
    g.point (P.first h.choose+P.span h.choose) - g.point (P.first h.choose)
  else 0

/-- No threshold is imposed when recording all positive returns for replay. -/
noncomputable def row (B : N) : GridReturns g 0 where
  index := P.indices B
  first := P.first
  last i := P.first i + P.span i
  inside i hi := ⟨Nat.lt_add_of_pos_right (P.positive _ (P.mem_indices.mp hi).1),
    P.within _ (P.mem_indices.mp hi).1⟩
  separate i hi j hj hne := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inl (P.order i (P.mem_indices.mp hi).1 j (P.mem_indices.mp hj).1 h)
    · exact Or.inr (P.order j (P.mem_indices.mp hj).1 i (P.mem_indices.mp hi).1 h)
  long _ _ := Nat.zero_le _
  kept := P.span
  kept_le _ _ := by simp
  vector := P.commonVector B
  common i hi := by
    classical
    have hn : (P.indices B).Nonempty := ⟨i, hi⟩
    rw [commonVector, dite_eq_left hn]
    have a := P.mem_indices.mp hi
    have b := P.mem_indices.mp hn.choose_spec
    exact P.common _ a.1 _ b.1 (a.2.trans b.2.symm)
  zero_if_empty h := by simp [commonVector, h]

private theorem multiset_map_as_sum {α β : Type*} (s : Finset α) (f : α → β) :
    s.val.map f = ∑ i ∈ s, ({f i} : Multiset β) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, ih, Multiset.singleton_add]

/-- Passing to label fibers preserves the entire multiset of lengths. -/
theorem row_inventory [Fintype N] :
    ∑ B, (P.row B).index.val.map (fun i => (B, (P.row B).last i-(P.row B).first i)) =
      ∑ i ∈ Finset.range P.count, ({(P.label i, P.span i)} : Multiset (N × ℕ)) := by
  classical
  let f (i : ℕ) : Multiset (N×ℕ) := {(P.label i,P.span i)}
  have he := Finset.sum_fiberwise_of_maps_to (s := Finset.range P.count) (t := Finset.univ)
    (g := P.label) (fun i _ => Finset.mem_univ _) f
  apply Eq.trans _ he
  apply Finset.sum_congr rfl
  intro B _
  rw [multiset_map_as_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have h := (P.mem_indices.mp hi).2
  simp [row, f, h]

end Table

private def entry {α : Type*} (l : List α) (fallback : α) (i : ℕ) : α := l[i]?.getD fallback

private theorem entry_eq {α : Type*} {l : List α} (fallback : α) {i : ℕ} (hi : i < l.length) :
    entry l fallback i = l[i] := by simp [entry, List.getElem?_eq_getElem hi]

private theorem list_inventory {α β : Type*} (l : List α) (fallback : α) (f : α → β) :
    ∑ i ∈ Finset.range l.length, ({f (entry l fallback i)} : Multiset β) = (l.map f : List β) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [entry, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some] at *
    rw [ih, add_comm, Multiset.singleton_add]
    rfl

private theorem slot_inventory (marks : List (Mark G)) (offset : ℕ) :
    slotSizes (marks.map Mark.record) =
      ((slotsAt marks offset).map (fun e => (e.2.label,e.2.word.length)) : List (N × ℕ)) := by
  induction marks generalizing offset with
  | nil => rfl
  | cons m rest ih =>
    cases m with
    | inl t => simpa [slotsAt, slotSizes, Mark.record] using ih (offset+1)
    | inr p =>
      by_cases h : p.word = []
      · simpa [h, slotsAt, slotSizes, Mark.record] using ih offset
      · have hn : p.word.length ≠ 0 := by simpa using h
        simpa [h, hn, slotsAt, slotSizes, Mark.record] using congrArg (Multiset.cons (p.label,p.word.length))
          (ih (offset+p.word.length))

/-- An actual node can be supplied without specifying any of its return intervals. -/
structure Occurrence (G : Grammar N F T) (start : N) (initial : List F) (g : GridWord) (letter : T → Plane) where
  root : N
  stack : List F
  word : List T
  tree : Tree G root stack word
  left : List T
  right : List T
  outside : Context G start initial root stack left right
  read : Reads g letter (left ++ word ++ right)

namespace Occurrence

variable {start : N} {initial : List F} {g : GridWord} {letter : T → Plane}
    (O : Occurrence G start initial g letter)

def slots := slotsAt (O.tree.frontier 1) O.left.length
def fallback : ℕ × Packed G := (0, ⟨O.root, O.stack, O.word, O.tree⟩)
def item (i : ℕ) := entry O.slots O.fallback i

theorem item_mem {i : ℕ} (hi : i < O.slots.length) : O.item i ∈ O.slots := by
  rw [item, entry_eq _ hi]
  exact List.getElem_mem hi

theorem slot_reads {j : ℕ} {p : Packed G} (mem : (j,p) ∈ slotsAt (O.tree.frontier 1) O.left.length) :
    p.word ≠ [] ∧ j + p.word.length ≤ g.size ∧
    g.point (j+p.word.length) - g.point j = displacement letter p.word := by
  obtain ⟨l, r, hword, hpos, _, hne⟩ := slot_factor mem
  rw [O.tree.spells] at hword
  have full : O.left ++ O.word ++ O.right = (O.left ++ l) ++ p.word ++ (r ++ O.right) := by
    rw [hword]
    simp only [List.append_assoc]
  have hp : j = (O.left ++ l).length := by simpa using hpos
  exact ⟨hne, hp ▸ O.read.factor (O.left ++ l) _ _ full⟩

theorem item_factor {i : ℕ} (hi : i < O.slots.length) :
    (O.item i).2.word ≠ [] ∧ (O.item i).1 + (O.item i).2.word.length ≤ g.size ∧
    g.point ((O.item i).1+(O.item i).2.word.length) - g.point (O.item i).1 = displacement letter (O.item i).2.word :=
  O.slot_reads (O.item_mem hi)

noncomputable def table (sound : ∀ w, Derives G start initial w → displacement letter w = 0) : Table g N where
  count := O.slots.length
  label i := (O.item i).2.label
  first i := (O.item i).1
  span i := (O.item i).2.word.length
  positive i hi := List.length_pos_iff_ne_nil.mpr (O.item_factor hi).1
  within i hi := (O.item_factor hi).2.1
  order i hi j hj hij := by
    have h := (slots_ordered (O.tree.frontier 1) O.left.length).rel_getElem_of_lt hi hj hij
    simpa only [item, entry_eq _ hi, entry_eq _ hj] using h
  common i hi j hj hlabel := by
    have mi := (O.item_mem hi)
    have mj := (O.item_mem hj)
    obtain ⟨_,_,_,_,hi',_⟩ := slot_factor (p := (O.item i).2) (j := (O.item i).1) mi
    obtain ⟨_,_,_,_,hj',_⟩ := slot_factor (p := (O.item j).2) (j := (O.item j).1) mj
    rw [(O.item_factor hi).2.2, (O.item_factor hj).2.2]
    exact O.tree.same_return_displacement letter O.outside sound hi' hj' hlabel

theorem table_exact [Fintype N] (sound : ∀ w, Derives G start initial w → displacement letter w = 0) :
    slotSizes ((O.tree.frontier 1).map Mark.record) =
      ∑ B, ((O.table sound).row B).index.val.map
        (fun i => (B, ((O.table sound).row B).last i-((O.table sound).row B).first i)) := by
  rw [Table.row_inventory, slot_inventory (O.tree.frontier 1) O.left.length]
  exact (list_inventory O.slots O.fallback (fun p => (p.2.label,p.2.word.length))).symm

/-- The production tree, context and grid prefixes supply every field of the
frame estimate. No return interval or multiplicity is an input here. -/
noncomputable def observation [Fintype N] (sound : ∀ w, Derives G start initial w → displacement letter w = 0) :
    Observation G start initial g := by
  cases O with
  | mk a σ w d l r outside read =>
    cases σ with
    | nil => exact .base ⟨a, l, r, outside, w, d.derives⟩
    | cons f σ =>
      let O : Occurrence G start initial g letter := ⟨a, f::σ, w, d, l, r, outside, read⟩
      exact .frame {
        root := a, top := f, suffix := σ, pieces := (d.frontier 1).map Mark.record,
        valid := d.mark_valid (n := 1), upper := d.marked_above,
        leftContext := l, rightContext := r, witness := w, context := outside, witness_ok := d.derives,
        returns := (O.table sound).row, slot_sizes := O.table_exact sound }

/-- All literals are kept, as are exactly the returns with fewer than `cutoff` letters. -/
def residual (cutoff : ℕ) : List T :=
  ((O.tree.frontier 1).map Mark.record).flatMap (Piece.gap (shortBelow cutoff))

private theorem literal_frontier (marks : List (Mark G)) (cutoff : ℕ)
    (hn : ∀ p : Packed G, Sum.inr p ∉ marks) :
    (marks.map Mark.record).flatMap (Piece.gap (shortBelow cutoff)) = marks.flatMap Mark.word := by
  induction marks with
  | nil => rfl
  | cons m rest ih =>
    cases m with
    | inl t =>
      simpa [Mark.record, Mark.word, Piece.gap] using congrArg (t :: ·) (ih (fun p hp => hn p (List.mem_cons_of_mem _ hp)))
    | inr p => exact (hn p (List.mem_cons_self ..)).elim

theorem observation_residual [Fintype N] (sound : ∀ w, Derives G start initial w → displacement letter w = 0)
    (cutoff : ℕ) : (O.observation sound).residual cutoff = O.residual cutoff := by
  cases O with
  | mk a σ w d l r outside read =>
    cases σ with
    | nil =>
      change w = ((d.frontier 1).map Mark.record).flatMap (Piece.gap (shortBelow cutoff))
      rw [literal_frontier _ _ d.bottom_has_no_return, d.spells]
    | cons f σ => rfl

end Occurrence

/-- Uniform `o(N)` displacement for *actual* one-frame frontiers in any finite
family of successful subtrees at each size. The only link between the input
word's path and the grammar is equality of its prefix values. The shapes,
depths, arities, stacks and multiplicities may vary without bounds. -/
theorem uniform_frontier_displacement [Fintype N] [Finite F] [Finite T]
    {start : N} {initial : List F} (A : RadialWords) (letter : T → Plane)
    (hletter : ∀ t, ‖letter t‖ ≤ 1) (sound : ∀ w, Derives G start initial w → displacement letter w = 0)
    {Node : ℕ → Type*} [∀ n, Fintype (Node n)] (root : ∀ n, Node n)
    (occ : (n : ℕ) → Node n → Occurrence G start initial (A.grid n) letter) :
    ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∀ n x,
      ‖displacement letter ((occ n x).residual (A.cutoff n))‖ / (A.grid n).size ≤ η n := by
  obtain ⟨η, hη, h⟩ := uniform_observed_gaps A root (fun n x => (occ n x).observation sound) letter hletter sound
  exact ⟨η, hη, fun n x => by simpa only [Occurrence.observation_residual] using h n x⟩

#print axioms Reads.factor
#print axioms Table.row_inventory
#print axioms Occurrence.observation_residual
#print axioms uniform_frontier_displacement

end Marsh.MarkedGap

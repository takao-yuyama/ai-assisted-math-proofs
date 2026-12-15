import Marsh.GrammarCutTree
import Marsh.MarkedGap

/-! Exact counting over the actual long middle-return occurrences, together
with their one-label grid rows for the finite heavy-path theorem. -/
namespace Marsh.PushMass
open Finset Set
open Marsh.ReturnReplay Marsh.MarkedDerivation Marsh.ConcreteSupports Marsh.GrammarCutTree
open Marsh.ReturnForks Marsh.ReturnRadial Marsh.MarkedGap
open scoped BigOperators
universe u v z
variable {N : Type u} {F : Type v} {T : Type z} {G : Grammar N F T}

noncomputable def longSlots (mid : Located G) (h : ℕ) : Finset (Located G) := by
  classical
  exact (pieces mid).toFinset.filter (fun j => h ≤ j.2.word.length)

@[simp] theorem long_mem {mid j : Located G} {h : ℕ} :
    j ∈ longSlots mid h ↔ j ∈ pieces mid ∧ h ≤ j.2.word.length := by
  classical
  simp [longSlots]

theorem kept_disjoint {n : ℕ} {s t : Set ℕ} (h : Disjoint s t) :
    Disjoint (kept n s) (kept n t) := by
  classical
  exact Finset.disjoint_left.mpr (fun _ hx hy => Set.disjoint_left.mp h
    (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2)

/-- Every retained position is counted once, even at a push of arbitrary arity. -/
theorem push_count {a b : N} {f : F} {σ : List F} {w : List T} (hr : G (.push a b f))
    (d : Tree G b (f::σ) w) (n o h : ℕ) :
    (kept n (support (located o (.push hr d)) h)).card =
      (kept n (support (located o d) h)).card +
        ∑ j ∈ longSlots (located o d) h, (kept n (support j h)).card := by
  classical
  let mid := located o d
  let S := longSlots mid h
  let H := fun j : Located G => kept n (support j h)
  have sets : kept n (support (located o (.push hr d)) h) =
      kept n (support mid h) ∪ S.biUnion H := by
    ext x
    simp only [kept,Finset.mem_filter,Finset.mem_range,Finset.mem_union,Finset.mem_biUnion]
    rw [concrete_push_split]
    simp only [Set.mem_union,Set.mem_iUnion,SlotType,Subtype.exists,H,kept,Finset.mem_filter,Finset.mem_range,
      mid,S,long_mem,exists_prop]
    grind
  have no : Disjoint (kept n (support mid h)) (S.biUnion H) := by
    apply Finset.disjoint_left.mpr
    intro x htop hrest
    obtain ⟨j,hj,hx⟩ := Finset.mem_biUnion.mp hrest
    let j' : SlotType mid := ⟨j,(long_mem.mp hj).1⟩
    have hl : (pushPartition mid h).LongMid j' := by
      change h ≤ j.2.word.length; exact (long_mem.mp hj).2
    have dis := (pushPartition mid h).upper_continued_disjoint (j:=j') hl
    rw [concrete_upper,concrete_lower] at dis
    exact Finset.disjoint_left.mp (kept_disjoint dis) htop (by simpa [j',H] using hx)
  have pair : (S : Set (Located G)).PairwiseDisjoint H := by
    intro j hj k hk diff
    apply kept_disjoint
    exact (slot_disjoint (ms:=mid.2.tree.frontier 1) (base:=mid.1)
      (long_mem.mp hj).1 (long_mem.mp hk).1 diff).mono (fun _ hx => hx.1) (fun _ hx => hx.1)
  rw [sets,Finset.card_union_of_disjoint no, Finset.card_biUnion pair]

theorem branch_count {a b c : N} {σ : List F} {w v : List T} (hr : G (.branch a b c))
    (l : Tree G b σ w) (r : Tree G c σ v) (n o h : ℕ) :
    (kept n (support (located o (.branch hr l r)) h)).card =
      (kept n (support (located o l) h)).card +
      (kept n (support (located (o+w.length) r) h)).card := by
  classical
  have split := branch_split hr l r o
  rw [split.support_partition]
  have unite (s t : Set ℕ) : kept n (s∪t) = kept n s ∪ kept n t := by
    ext x; simp [kept,and_or_left]
  rw [unite]
  apply Finset.card_union_of_disjoint
  exact kept_disjoint (split.disjoint.mono (fun _ hx => hx.1) (fun _ hx => hx.1))

noncomputable def byLabel (mid : Located G) (h : ℕ) (B : N) : Finset (Located G) := by
  classical
  exact (longSlots mid h).filter (fun j => j.2.label = B)

@[simp] theorem mem_byLabel {mid j : Located G} {h : ℕ} {B : N} :
    j ∈ byLabel mid h B ↔ j ∈ longSlots mid h ∧ j.2.label = B := by
  classical
  simp only [byLabel,Finset.mem_filter]

noncomputable def item (A : Finset (Located G)) (fallback : Located G) (i : ℕ) : Located G :=
  if hi : i < A.card then (A.equivFin.symm ⟨i,hi⟩).val else fallback

theorem item_mem {A : Finset (Located G)} {p : Located G} {i : ℕ} (hi : i < A.card) : item A p i ∈ A := by
  simp [item,hi]

theorem item_inj {A : Finset (Located G)} {p : Located G} {i j : ℕ} (hi : i < A.card) (hj : j < A.card)
    (same : item A p i = item A p j) : i = j := by
  simp only [item,hi,hj,↓reduceDIte] at same
  have eq := A.equivFin.symm.injective (Subtype.ext same)
  exact congrArg Fin.val eq

theorem sum_items {V : Type*} [AddCommMonoid V] (A : Finset (Located G)) (p : Located G)
    (v : Located G → V) : ∑ i ∈ Finset.range A.card, v (item A p i) = ∑ j ∈ A, v j := by
  classical
  calc
    _ = ∑ i : Fin A.card, v (item A p i) := (Fin.sum_univ_eq_sum_range _ _).symm
    _ = ∑ j : A, v j := by simpa [item] using (Equiv.sum_comp A.equivFin.symm (fun j => v j.val))
    _ = _ := Finset.sum_coe_sort A v

/-- A concrete labelled row at this node. The retained field is the cardinality
of the *lower* support, not the full length of its return. -/
noncomputable def gridRow (g : GridWord) (mid : Located G) (h : ℕ) (B : N)
    (within : ∀ j ∈ pieces mid, j.1+j.2.word.length ≤ g.size)
    (same : ∀ j ∈ pieces mid, ∀ k ∈ pieces mid, j.2.label=k.2.label →
      g.point (j.1+j.2.word.length)-g.point j.1 = g.point (k.1+k.2.word.length)-g.point k.1) :
    GridReturns g h := by
  classical
  let A := byLabel mid h B
  let get := item A mid
  let value := fun j : Located G => g.point (j.1+j.2.word.length)-g.point j.1
  let commonV := if hn : A.Nonempty then value hn.choose else 0
  have hit (i : ℕ) (hi : i < A.card) : get i ∈ pieces mid ∧ h ≤ (get i).2.word.length ∧ (get i).2.label = B := by
    have hi' := mem_byLabel.mp (item_mem (p:=mid) hi)
    exact ⟨(long_mem.mp hi'.1).1,(long_mem.mp hi'.1).2,hi'.2⟩
  exact {
    index := Finset.range A.card
    first := fun i => (get i).1
    last := fun i => (get i).1+(get i).2.word.length
    inside := by
      intro i hi
      have hs := (hit i (Finset.mem_range.mp hi)).1
      exact ⟨Nat.lt_add_of_pos_right (piece_inside hs).2.2,within _ hs⟩
    separate := by
      intro i hi j hj ne
      have ha := Finset.mem_range.mp hi
      have hb := Finset.mem_range.mp hj
      have sep := slot_disjoint (ms:=mid.2.tree.frontier 1) (base:=mid.1)
        (hit _ ha).1 (hit _ hb).1 (fun eq => ne (item_inj ha hb eq))
      have pa := (piece_inside (hit _ ha).1).2.2
      have pb := (piece_inside (hit _ hb).1).2.2
      by_contra! hh
      let x := max (get i).1 (get j).1
      have mem1 : x ∈ body (get i) := by
        change (get i).1 ≤ max (get i).1 (get j).1 ∧ max (get i).1 (get j).1 < (get i).1+(get i).2.word.length; omega
      have mem2 : x ∈ body (get j) := by
        change (get j).1 ≤ max (get i).1 (get j).1 ∧ max (get i).1 (get j).1 < (get j).1+(get j).2.word.length; omega
      exact Set.disjoint_left.mp sep mem1 mem2
    long := fun i hi => by simpa using (hit i (Finset.mem_range.mp hi)).2.1
    kept := fun i => (kept g.size (support (get i) h)).card
    kept_le := fun _ _ => by simpa using kept_body_bound g.size _ h
    vector := commonV
    common := by
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hn : A.Nonempty := Finset.card_pos.mp (by omega)
      have spec := mem_byLabel.mp hn.choose_spec
      simpa only [commonV,dite_eq_left hn,value] using same _ (hit _ hi').1 _ (long_mem.mp spec.1).1
        ((hit _ hi').2.2.trans spec.2.symm)
    zero_if_empty := by
      intro empty
      have emp : ¬A.Nonempty := by
        intro ha
        have hz : 0 ∈ Finset.range A.card := Finset.mem_range.mpr (Finset.card_pos.mpr ha)
        rw [empty] at hz; exact Finset.notMem_empty _ hz
      simp [commonV,emp]
  }

theorem gridRow_total (g : GridWord) (mid : Located G) (h : ℕ) (B : N)
    (within : ∀ j ∈ pieces mid, j.1+j.2.word.length ≤ g.size)
    (same : ∀ j ∈ pieces mid, ∀ k ∈ pieces mid, j.2.label=k.2.label →
      g.point (j.1+j.2.word.length)-g.point j.1 = g.point (k.1+k.2.word.length)-g.point k.1) :
    (gridRow g mid h B within same).row.total =
      (∑ j ∈ byLabel mid h B, ((kept g.size (support j h)).card : ℝ))/g.size := by
  classical
  change (∑ i ∈ Finset.range (byLabel mid h B).card,
    ((kept g.size (support (item (byLabel mid h B) mid i) h)).card:ℝ)/g.size) = _
  rw [← Finset.sum_div]
  exact congrArg (fun x : ℝ => x/g.size) (sum_items (byLabel mid h B) mid (fun j => ((kept g.size (support j h)).card:ℝ)))

theorem gridRow_light (g : GridWord) (mid : Located G) (h : ℕ) (B : N)
    (within : ∀ j ∈ pieces mid, j.1+j.2.word.length ≤ g.size)
    (same : ∀ j ∈ pieces mid, ∀ k ∈ pieces mid, j.2.label=k.2.label →
      g.point (j.1+j.2.word.length)-g.point j.1 = g.point (k.1+k.2.word.length)-g.point k.1)
    (μ : ℝ) (light : ∀ j ∈ longSlots mid h, ((kept g.size (support j h)).card : ℝ)/g.size ≤ μ) :
    ∀ i ∈ (gridRow g mid h B within same).row.index, (gridRow g mid h B within same).row.retained i ≤ μ := by
  intro i hi
  exact light _ (mem_byLabel.mp (item_mem (p:=mid) (Finset.mem_range.mp hi))).1

theorem push_grid_totals [Fintype N] {a b : N} {f : F} {σ : List F} {w : List T}
    (hr : G (.push a b f)) (d : Tree G b (f::σ) w) (g : GridWord) (o h : ℕ)
    (within : ∀ j ∈ pieces (located o d), j.1+j.2.word.length ≤ g.size)
    (same : ∀ j ∈ pieces (located o d), ∀ k ∈ pieces (located o d), j.2.label=k.2.label →
      g.point (j.1+j.2.word.length)-g.point j.1 = g.point (k.1+k.2.word.length)-g.point k.1) :
    ((kept g.size (support (located o (.push hr d)) h)).card : ℝ)/g.size -
      ((kept g.size (support (located o d) h)).card : ℝ)/g.size =
      ∑ B, (gridRow g (located o d) h B within same).row.total := by
  classical
  simp_rw [gridRow_total]
  rw [← Finset.sum_div, ← sub_div]
  congr 1
  have H := congrArg (fun n : ℕ => (n : ℝ)) (push_count hr d g.size o h)
  simp only [Nat.cast_add,Nat.cast_sum] at H
  have grouped := Finset.sum_fiberwise_of_maps_to (s := longSlots (located o d) h) (t := Finset.univ)
    (g := fun j => j.2.label) (fun _ _ => Finset.mem_univ _)
    (fun j => ((kept g.size (support j h)).card : ℝ))
  rw [show (∑ B, ∑ j ∈ byLabel (located o d) h B, ((kept g.size (support j h)).card : ℝ)) =
    ∑ j ∈ longSlots (located o d) h, ((kept g.size (support j h)).card : ℝ) from grouped]
  linarith

#print axioms push_grid_totals

#print axioms push_count
#print axioms gridRow

end Marsh.PushMass

import WellNestedWordProblem.FiniteCyclicHierarchy.StablePairs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin

/-! A finite set of oriented faces is live when each face has a successor
in the set. At one step a minimal live set may lose faces. If it loses
none, every one of its successive pairs must survive. Along a sequence
of steps, choose a live subset of least size over all future levels.
Its successive pairs persist. Once stable pairs reflect to earlier levels,
this forces every minimal live set at those levels to persist as well. -/

namespace WellNestedWordProblem.FiniteCyclicHierarchy.StablePairs

variable {α β : Type} {R S T : α → α → Prop} {W : Finset α}

def Live (R : α → α → Prop) (W : Finset α) : Prop :=
  W.Nonempty ∧ ∀ x ∈ W, ∃ y ∈ W, R x y

structure MinimalLive (R : α → α → Prop) (W : Finset α) : Prop where
  live : Live R W
  minimal : ∀ U : Finset α, U ⊆ W → Live R U → U = W

def Advances (R S : α → α → Prop) : Prop :=
  ∀ W, MinimalLive R W → ∃ U, U ⊆ W ∧ Live S U ∧
    (U = W → ∀ x ∈ W, ∀ y ∈ W, R x y → S x y)

/-- A nonempty family closed under some choice of successors contains
the entire minimal live set. -/
theorem MinimalLive.propagate (h : MinimalLive R W) (P : α → Prop)
    (start : ∃ x ∈ W, P x)
    (step : ∀ x ∈ W, P x → ∃ y ∈ W, R x y ∧ P y) : ∀ x ∈ W, P x := by
  classical
  let U := W.filter P
  have good : Live R U := by
    obtain ⟨x, hx, px⟩ := start
    refine ⟨⟨x, Finset.mem_filter.mpr ⟨hx, px⟩⟩, fun a ha => ?_⟩
    obtain ⟨hw, pa⟩ := Finset.mem_filter.mp ha
    obtain ⟨b, hb, ab, pb⟩ := step a hw pa
    exact ⟨b, Finset.mem_filter.mpr ⟨hb, pb⟩, ab⟩
  have all := h.minimal U (Finset.filter_subset P W) good
  intro x hx
  exact (Finset.mem_filter.mp (show x ∈ U from all.symm ▸ hx)).2

/-- Any choice of successors on a minimal live set is a permutation. -/
theorem MinimalLive.bijective (h : MinimalLive R W) (f : W → W)
    (follows : ∀ x, R x.val (f x).val) : Function.Bijective f := by
  have onto : Function.Surjective f := by
    let P (x : α) := ∃ y, (f y).val = x
    obtain ⟨a, ha⟩ := h.live.1
    have all : ∀ x ∈ W, P x := by
      refine h.propagate P ⟨_, (f ⟨a, ha⟩).property, ⟨a, ha⟩, rfl⟩ ?_
      intro x hx _
      exact ⟨_, (f ⟨x, hx⟩).property, follows ⟨x, hx⟩, ⟨x, hx⟩, rfl⟩
    intro x
    obtain ⟨y, hy⟩ := all x.val x.property
    exact ⟨y, Subtype.ext hy⟩
  exact ⟨Finite.injective_iff_surjective.mpr onto, onto⟩

/-- A directed shortcut would allow a proper live subset. -/
theorem MinimalLive.unique_next (h : MinimalLive R W) {x y z : α}
    (hx : x ∈ W) (hy : y ∈ W) (hz : z ∈ W) (xy : R x y) (xz : R x z) : y = z := by
  classical
  choose f hf using (show ∀ a : W, ∃ b : W, R a.val b.val from fun a => by
    obtain ⟨b, hb, ab⟩ := h.live.2 a.val a.property
    exact ⟨⟨b, hb⟩, ab⟩)
  let e : W := ⟨x, hx⟩
  let changeAt (b : W) (a : W) := if a = e then b else f a
  have bij (b : W) (hb : R x b.val) : Function.Bijective (changeAt b) := by
    apply h.bijective
    intro a
    by_cases eq : a = e
    · subst a
      simpa [changeAt, e] using hb
    · simpa [changeAt, eq] using hf a
  obtain ⟨a, ha⟩ := (bij ⟨z, hz⟩ xz).surjective ⟨y, hy⟩
  by_cases eq : a = e
  · subst a
    exact (congrArg Subtype.val (show (⟨z, hz⟩ : W) = ⟨y, hy⟩ by simpa [changeAt] using ha)).symm
  · have hit : changeAt ⟨y, hy⟩ a = changeAt ⟨y, hy⟩ e := by simpa [changeAt, eq] using ha
    exact (eq ((bij ⟨y, hy⟩ xy).injective hit)).elim

/-- Among subsets live at some level from n on, minimize cardinality.
No assumption on the next relation is needed to choose the minimizer. -/
private theorem least_future (r : ℕ → α → α → Prop) (n : ℕ) (h : Live (r n) W) :
    ∃ m, n ≤ m ∧ ∃ U, U ⊆ W ∧ Live (r m) U ∧
      ∀ k, n ≤ k → ∀ B, B ⊆ U → Live (r k) B → B = U := by
  classical
  let candidate (s : ℕ) := ∃ m, n ≤ m ∧ ∃ U : Finset α, U ⊆ W ∧ Live (r m) U ∧ U.card = s
  have exists_size : ∃ s, candidate s := ⟨W.card, n, le_rfl, W, Finset.Subset.refl _, h, rfl⟩
  obtain ⟨m, nm, U, sub, good, size⟩ := Nat.find_spec exists_size
  refine ⟨m, nm, U, sub, good, fun k nk => ?_⟩
  intro B inside liveB
  apply Finset.eq_of_subset_of_card_le inside
  rw [size]
  exact Nat.find_min' exists_size ⟨k, nk, B, inside.trans sub, liveB, rfl⟩

theorem Live.exists_minimal (h : Live R W) : ∃ U, U ⊆ W ∧ MinimalLive R U := by
  obtain ⟨_, _, U, sub, good, minimum⟩ := least_future (fun _ => R) 0 h
  exact ⟨U, sub, ⟨good, minimum 0 le_rfl⟩⟩

/-- Allow a resolution and the successive block normalizations to be
assembled from separate steps on a common set of markings. -/
theorem Advances.trans (first : Advances R S) (second : Advances S T) : Advances R T := by
  intro A minimal
  obtain ⟨B, ba, liveB, keepB⟩ := first A minimal
  obtain ⟨C, cb, minC⟩ := liveB.exists_minimal
  obtain ⟨D, dc, liveD, keepD⟩ := second C minC
  refine ⟨D, (dc.trans cb).trans ba, liveD, ?_⟩
  intro same
  subst D
  have ca : C = A := Finset.Subset.antisymm (cb.trans ba) dc
  subst C
  have eq : B = A := Finset.Subset.antisymm ba cb
  subst B
  exact fun x hx y hy r => keepD rfl x hx y hy (keepB rfl x hx y hy r)

/-- Read a simple link cycle in its original order. The incoming spoke
identifies the face, so every live subset contains the entire cycle. -/
theorem minimalLive_of_cycle [DecidableEq α] (src dst : α → β) (a : ℕ → α) (n : ℕ)
    (positive : 0 < n) (closed : a n = a 0)
    (simple : ∀ i, i < n → ∀ j, j < n → src (a i) = src (a j) → i = j)
    (follows : ∀ i, i < n → R (a i) (a (i + 1)))
    (spokes : ∀ i, i < n → ∀ j, j < n → R (a i) (a j) → dst (a i) = src (a j)) :
    MinimalLive R ((Finset.range n).image a) := by
  classical
  let W := (Finset.range n).image a
  have inW {i : ℕ} (hi : i < n) : a i ∈ W :=
    Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
  have includeEnd {i : ℕ} (hi : i ≤ n) : a i ∈ W := by
    rcases hi.eq_or_lt with eq | lt
    · rw [eq, closed]
      exact inW positive
    · exact inW lt
  have incoming {i : ℕ} (hi : i < n) {y : α} (hy : y ∈ W) (edge : R (a i) y) :
      dst (a i) = src y := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    exact spokes i hi j (Finset.mem_range.mp hj) edge
  have unique {x y : α} (hx : x ∈ W) (hy : y ∈ W) (eq : src x = src y) : x = y := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    exact congrArg a (simple i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) eq)
  constructor
  · refine ⟨⟨a 0, inW positive⟩, ?_⟩
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have bound := Finset.mem_range.mp hi
    exact ⟨_, includeEnd bound, follows i bound⟩
  · intro U sub live
    have rest (i : ℕ) (start : a i ∈ U) (j : ℕ) (ij : i ≤ j) (jn : j ≤ n) : a j ∈ U := by
      induction j, ij using Nat.le_induction with
      | base => exact start
      | succ j _ ih =>
        obtain ⟨y, hy, edge⟩ := live.2 _ (ih (Nat.le_of_succ_le jn))
        have same := unique (sub hy) (includeEnd jn)
          ((incoming jn (sub hy) edge).symm.trans (incoming jn (includeEnd jn) (follows j jn)))
        exact same ▸ hy
    obtain ⟨x, hx⟩ := live.1
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (sub hx)
    have first : a 0 ∈ U := closed ▸ rest i hx n (Finset.mem_range.mp hi).le le_rfl
    apply Finset.Subset.antisymm sub
    intro y hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    exact rest 0 first j (Nat.zero_le _) (Finset.mem_range.mp hj).le

/-- The successors of a nonbacktracking minimal live set traverse
distinct starting spokes. Choose the shortest positive return to any
starting spoke. Its length is at least three, so the return closes
without retracing the previous side. -/
theorem MinimalLive.source_injective (h : MinimalLive R W) (src dst : α → β)
    (distinct : ∀ x ∈ W, src x ≠ dst x)
    (follow : ∀ x ∈ W, ∀ y ∈ W, R x y ↔ dst x = src y ∧ src x ≠ dst y) :
    ∀ x ∈ W, ∀ y ∈ W, src x = src y → x = y := by
  classical
  choose f hf using (show ∀ a : W, ∃ b : W, R a.val b.val from fun a => by
    obtain ⟨b, hb, ab⟩ := h.live.2 a.val a.property
    exact ⟨⟨b, hb⟩, ab⟩)
  have step (x : W) : dst x.val = src (f x).val ∧ src x.val ≠ dst (f x).val :=
    (follow x.val x.property _ (f x).property).mp (hf x)
  let returns (n : ℕ) := 0 < n ∧ ∃ a : W, src (f^[n] a).val = src a.val
  have found : ∃ n, returns n := by
    obtain ⟨a, ha⟩ := h.live.1
    let u : W := ⟨a, ha⟩
    let seen (b : α) := ∃ n : ℕ, 0 < n ∧ (f^[n] u).val = b
    have all : ∀ b ∈ W, seen b := by
      refine h.propagate seen ⟨_, (f u).property, 1, Nat.zero_lt_one, rfl⟩ ?_
      rintro b _ ⟨n, _, rfl⟩
      exact ⟨_, (f (f^[n] u)).property, hf _, n + 1, Nat.succ_pos _,
        congrArg Subtype.val (Function.iterate_succ_apply' f n u)⟩
    obtain ⟨n, pos, eq⟩ := all a ha
    exact ⟨n, pos, u, congrArg src eq⟩
  let n := Nat.find found
  obtain ⟨pos, a, back⟩ := Nat.find_spec found
  change 0 < n at pos
  let v (i : ℕ) := (f^[i] a).val
  have inW (i : ℕ) : v i ∈ W := (f^[i] a).property
  have edge (i : ℕ) : R (v i) (v (i + 1)) := by
    simpa only [v, Function.iterate_succ_apply'] using hf (f^[i] a)
  have eq (i : ℕ) : dst (v i) = src (v (i + 1)) :=
    ((follow _ (inW i) _ (inW (i + 1))).mp (edge i)).1
  change src (v n) = src (v 0) at back
  have large : 3 ≤ n := by
    by_contra small
    rcases (show n = 1 ∨ n = 2 by omega) with one | two
    · rw [one] at back
      exact distinct _ (inW 0) (back.symm.trans (eq 0).symm)
    · rw [two] at back
      exact (step a).2 (back.symm.trans (eq 1).symm)
  have noShort {i j : ℕ} (ij : i < j) (jn : j < n) (same : src (v i) = src (v j)) : False := by
    have ret : returns (j - i) := by
      refine ⟨by omega, f^[i] a, ?_⟩
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel ij.le]
      exact same.symm
    have le : n ≤ j - i := Nat.find_min' found ret
    omega
  have unique {i j : ℕ} (hi : i < n) (hj : j < n) (same : src (v i) = src (v j)) : i = j := by
    rcases lt_trichotomy i j with a | a | a
    · exact (noShort a hj same).elim
    · exact a
    · exact (noShort a hi same.symm).elim
  let U := (Finset.range n).image v
  have mem {i : ℕ} (hi : i < n) : v i ∈ U :=
    Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
  have sub : U ⊆ W := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact inW i
  have active : Live R U := by
    refine ⟨⟨_, mem pos⟩, ?_⟩
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have bound := Finset.mem_range.mp hi
    by_cases room : i + 1 < n
    · exact ⟨_, mem room, edge i⟩
    have last : i + 1 = n := by omega
    refine ⟨_, mem pos, (follow _ (inW i) _ (inW 0)).mpr ⟨?_, ?_⟩⟩
    · rw [eq, last, back]
    · intro repeated
      have bad := unique bound (show 1 < n by omega) (repeated.trans (eq 0))
      omega
  have covers : U = W := h.minimal U sub active
  intro x hx y hy same
  rw [← covers] at hx hy
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
  exact congrArg v (unique (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) same)

/-- A minimal live set for the nonbacktracking relation never contains
both directions of the same side. -/
theorem MinimalLive.no_reverse (h : MinimalLive R W) (src dst : α → β)
    (distinct : ∀ x ∈ W, src x ≠ dst x)
    (follow : ∀ x ∈ W, ∀ y ∈ W, R x y ↔ dst x = src y ∧ src x ≠ dst y)
    {x y : α} (hx : x ∈ W) (hy : y ∈ W) (same : dst x = src y) : src x ≠ dst y := by
  obtain ⟨z, hz, next⟩ := h.live.2 x hx
  have arrow := (follow x hx z hz).mp next
  have eq := h.source_injective src dst distinct follow z hz y hy (arrow.1.symm.trans same)
  exact eq ▸ arrow.2

/-- In a projected cyclic list, delete the degenerate faces. Each surviving
face eventually encounters another surviving face at its outgoing spoke.
The proof uses closure in the original minimal set, so no traversal order
or chosen permutation of faces is needed. -/
theorem MinimalLive.compress (h : MinimalLive R W) (src dst : α → β)
    (agree : ∀ x ∈ W, ∀ y ∈ W, R x y → dst x = src y)
    (nontrivial : ∃ x ∈ W, src x ≠ dst x)
    (glue : ∀ x ∈ W, ∀ y ∈ W, src x ≠ dst x → src y ≠ dst y → dst x = src y → S x y) :
    ∃ U, U ⊆ W ∧ Live S U ∧
      (U = W → ∀ x ∈ W, ∀ y ∈ W, R x y → S x y) := by
  classical
  let U := W.filter (fun x => src x ≠ dst x)
  have survives (x : α) (hx : x ∈ U) : src x ≠ dst x := (Finset.mem_filter.mp hx).2
  obtain ⟨a, ha, active⟩ := nontrivial
  refine ⟨U, Finset.filter_subset _ _, ⟨⟨a, Finset.mem_filter.mpr ⟨ha, active⟩⟩, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨inW, different⟩ := Finset.mem_filter.mp hx
    have next : ∃ y ∈ W, dst x = src y ∧ src y ≠ dst y := by
      by_contra missing
      let P (y : α) := dst x = src y
      obtain ⟨z, hz, xz⟩ := h.live.2 x inW
      have all : ∀ y ∈ W, P y := by
        refine h.propagate P ⟨z, hz, agree x inW z hz xz⟩ ?_
        intro y hy same
        have collapsed : src y = dst y := Classical.byContradiction
          (fun ne => missing ⟨y, hy, same, ne⟩)
        obtain ⟨w, hw, yw⟩ := h.live.2 y hy
        exact ⟨w, hw, yw, same.trans (collapsed.trans (agree y hy w hw yw))⟩
      exact different (all x inW).symm
    obtain ⟨y, hy, eq, stay⟩ := next
    exact ⟨y, Finset.mem_filter.mpr ⟨hy, stay⟩, glue x inW y hy different stay eq⟩
  · intro eq x hx y hy pair
    exact glue x hx y hy (survives x (eq.symm ▸ hx)) (survives y (eq.symm ▸ hy)) (agree x hx y hy pair)

/-- A fixed filter may, for instance, disallow an immediate return along
the same triangle with its two outside vertices exchanged. -/
def filtered (raw : ℕ → α → α → Prop) (allow : α → α → Prop) (n : ℕ) (x y : α) :=
  raw n x y ∧ allow x y

variable {G I : Type}

/-- Stable pairs reflect to earlier levels after a common time even if
the relation is restricted by any time-independent predicate. -/
theorem eventually_filtered_stableAt_iff [Group G] [Finite I]
    (raw : ℕ → (G × I) → (G × I) → Prop) (allow : (G × I) → (G × I) → Prop)
    (equivariant : ∀ n (a g h : G) (i j : I),
      raw n (a * g, i) (a * h, j) ↔ raw n (g, i) (h, j))
    (free : ∀ n (i j : I) (g h : G),
      raw n (1, i) (g, j) → raw n (1, i) (h, j) → g = h) :
    ∃ N : ℕ, ∀ n m (x y : G × I), N ≤ n → n ≤ m →
      (StableAt (filtered raw allow) n x y ↔ StableAt (filtered raw allow) m x y) := by
  obtain ⟨N, reflect⟩ := eventually_stableAt_iff raw equivariant free
  refine ⟨N, fun n m x y late nm => ⟨fun s => s.mono nm, fun s k nk => ?_⟩⟩
  have persistent : StableAt raw m x y := fun l ml => (s l ml).1
  exact ⟨(reflect n m x y late nm).mpr persistent k nk, (s m le_rfl).2⟩

/-- A live set at a sufficiently late stage contains a nonempty subset
whose successor relation is permanent, starting at that stage. -/
theorem Live.exists_stable_subset
    {r : ℕ → (G × I) → (G × I) → Prop} {n : ℕ} {A : Finset (G × I)}
    (h : Live (r n) A) (advance : ∀ k, Advances (r k) (r (k + 1)))
    (reflect : ∀ m (x y : G × I), n ≤ m → StableAt r m x y → StableAt r n x y) :
    ∃ U, U ⊆ A ∧ Live (StableAt r n) U := by
  obtain ⟨m, nm, U, inside, liveM, minimum⟩ := least_future r n h
  have survives (k : ℕ) (mk : m ≤ k) :
      Live (r k) U ∧ ∀ x ∈ U, ∀ y ∈ U, r m x y → r k x y := by
    induction k, mk using Nat.le_induction with
    | base => exact ⟨liveM, fun _ _ _ _ p => p⟩
    | succ k mk ih =>
      have minimal : MinimalLive (r k) U := ⟨ih.1, minimum k (nm.trans mk)⟩
      obtain ⟨B, sub, next, keep⟩ := advance k U minimal
      have same : B = U := minimum (k + 1) (nm.trans (Nat.le_succ_of_le mk)) B sub next
      subst B
      exact ⟨next, fun x hx y hy e => keep rfl x hx y hy (ih.2 x hx y hy e)⟩
  refine ⟨U, inside, liveM.1, fun x hx => ?_⟩
  obtain ⟨y, hy, rxy⟩ := liveM.2 x hx
  exact ⟨y, hy, reflect m x y nm (fun k mk => (survives k mk).2 x hx y hy rxy)⟩

/-- The permanent successor in the subset must be the original successor
because minimal live sets have unique successors. -/
theorem MinimalLive.stable
    {r : ℕ → (G × I) → (G × I) → Prop} {n : ℕ} {A : Finset (G × I)}
    (h : MinimalLive (r n) A) (advance : ∀ k, Advances (r k) (r (k + 1)))
    (reflect : ∀ m (x y : G × I), n ≤ m → StableAt r m x y → StableAt r n x y)
    {x y : G × I} (hx : x ∈ A) (hy : y ∈ A) (pair : r n x y) :
    StableAt r n x y := by
  obtain ⟨U, sub, stable⟩ := h.live.exists_stable_subset advance reflect
  have same : U = A := h.minimal U sub ⟨stable.1, fun a ha => by
    obtain ⟨b, hb, arrow⟩ := stable.2 a ha
    exact ⟨b, hb, arrow n le_rfl⟩⟩
  subst U
  obtain ⟨z, hz, persists⟩ := stable.2 x hx
  exact (h.unique_next hx hz hy (persists n le_rfl) pair) ▸ persists

theorem eventually_minimalLive_stable
    (r : ℕ → (G × I) → (G × I) → Prop)
    (reflect : ∃ N : ℕ, ∀ n m (x y : G × I), N ≤ n → n ≤ m →
      (StableAt r n x y ↔ StableAt r m x y))
    (advance : ∀ k, Advances (r k) (r (k + 1))) :
    ∃ N : ℕ, ∀ n, N ≤ n → ∀ W, MinimalLive (r n) W →
      ∀ x ∈ W, ∀ y ∈ W, r n x y → StableAt r n x y := by
  obtain ⟨N, reflect⟩ := reflect
  exact ⟨N, fun n late _ h _ hx _ hy pair =>
    h.stable advance (fun m x y nm => (reflect n m x y late nm).mpr) hx hy pair⟩

/-- Eventual permanence of all consecutive sides in simple cones. Only
the unfiltered relation needs equivariance and a free action on sides. -/
theorem eventually_filtered_minimalLive_stable [Group G] [Finite I]
    (raw : ℕ → (G × I) → (G × I) → Prop) (allow : (G × I) → (G × I) → Prop)
    (equivariant : ∀ n (a g h : G) (i j : I),
      raw n (a * g, i) (a * h, j) ↔ raw n (g, i) (h, j))
    (free : ∀ n (i j : I) (g h : G),
      raw n (1, i) (g, j) → raw n (1, i) (h, j) → g = h)
    (advance : ∀ k, Advances (filtered raw allow k) (filtered raw allow (k + 1))) :
    ∃ N : ℕ, ∀ n, N ≤ n → ∀ W, MinimalLive (filtered raw allow n) W →
      ∀ x ∈ W, ∀ y ∈ W, filtered raw allow n x y → StableAt (filtered raw allow) n x y :=
  eventually_minimalLive_stable _ (eventually_filtered_stableAt_iff raw allow equivariant free) advance

/-- An interface for a geometric definition of simple cones. The forward
implication identifies which pairs are covered by the conclusion. The
reverse implication permits the geometric shortening step to be used on
a minimal live subset of an arbitrary forward image. -/
theorem eventually_cone_stable [Group G] [Finite I]
    (raw : ℕ → (G × I) → (G × I) → Prop) (allow : (G × I) → (G × I) → Prop)
    (cone : ℕ → Finset (G × I) → Prop)
    (equivariant : ∀ n (a g h : G) (i j : I),
      raw n (a * g, i) (a * h, j) ↔ raw n (g, i) (h, j))
    (free : ∀ n (i j : I) (g h : G),
      raw n (1, i) (g, j) → raw n (1, i) (h, j) → g = h)
    (geometry : ∀ n W, cone n W ↔ MinimalLive (filtered raw allow n) W)
    (step : ∀ n W, cone n W → ∃ U, U ⊆ W ∧ Live (filtered raw allow (n + 1)) U ∧
      (U = W → ∀ x ∈ W, ∀ y ∈ W, filtered raw allow n x y → filtered raw allow (n + 1) x y)) :
    ∃ N : ℕ, ∀ n, N ≤ n → ∀ W, cone n W →
      ∀ x ∈ W, ∀ y ∈ W, filtered raw allow n x y → StableAt (filtered raw allow) n x y := by
  obtain ⟨N, permanent⟩ := eventually_filtered_minimalLive_stable raw allow equivariant free
    (fun n W h => step n W ((geometry n W).mpr h))
  exact ⟨N, fun n late W h => permanent n late W ((geometry n W).mp h)⟩

end WellNestedWordProblem.FiniteCyclicHierarchy.StablePairs

#print axioms WellNestedWordProblem.FiniteCyclicHierarchy.StablePairs.MinimalLive.propagate
#print axioms WellNestedWordProblem.FiniteCyclicHierarchy.StablePairs.Live.exists_minimal
#print axioms WellNestedWordProblem.FiniteCyclicHierarchy.StablePairs.Advances.trans
#print axioms WellNestedWordProblem.FiniteCyclicHierarchy.StablePairs.eventually_filtered_minimalLive_stable
#print axioms WellNestedWordProblem.FiniteCyclicHierarchy.StablePairs.eventually_cone_stable
#print axioms WellNestedWordProblem.FiniteCyclicHierarchy.StablePairs.MinimalLive.source_injective
#print axioms WellNestedWordProblem.FiniteCyclicHierarchy.StablePairs.MinimalLive.no_reverse
#print axioms WellNestedWordProblem.FiniteCyclicHierarchy.StablePairs.MinimalLive.compress
#print axioms WellNestedWordProblem.FiniteCyclicHierarchy.StablePairs.minimalLive_of_cycle

import Marsh.TypedCompactness

/-!
# Passage from vanishing separation to one fewer chord type

Empty rows accommodate fewer than the declared maximum number of types.
Their arbitrary assigned prototypes play no role in a saturated family.
-/

namespace Marsh.TypedCompactness

open Set Filter
open scoped Topology BigOperators
open EqualChordMass

/-- One of the q labels is inactive, a prototype is small, or two different
labels have close prototypes. In particular duplicate occupied prototypes
satisfy the last alternative at every nonnegative tolerance. -/
def DeficientAt {q D B t z} (A : Configuration q D B t z) (ε : ℝ) : Prop :=
  (∃ i, ¬(A.row i).tiles.Nonempty) ∨ (∃ i, ‖A.value i‖ ≤ ε) ∨
    ∃ i j, i ≠ j ∧ ‖A.value i - A.value j‖ ≤ ε

noncomputable def occupied {q D B t} (A : Configuration q D B t) : Finset (Fin q) :=
  Finset.univ.filter fun i => (A.row i).tiles.Nonempty

noncomputable def used {q D B t} (A : Configuration q D B t) : Finset Endpoints :=
  (occupied A).image A.value

theorem used_mem {q D B t} {A : Configuration q D B t} {i : Fin q}
    (h : (A.row i).tiles.Nonempty) : A.value i ∈ used A :=
  Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)

theorem saturated_labels {q D B t} {A : Configuration q D B t} (h : q ≤ (used A).card) :
    (∀ i, (A.row i).tiles.Nonempty) ∧ Function.Injective A.value := by
  classical
  have upper : (occupied A).card ≤ q := by simpa using (Finset.card_le_univ (occupied A))
  have first : (used A).card ≤ (occupied A).card := Finset.card_image_le
  have eq : occupied A = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa using h.trans first)
  have heq : (used A).card = (occupied A).card := le_antisymm first (upper.trans h)
  have inj := Finset.injOn_of_card_image_eq (f := A.value) (s := occupied A) heq
  constructor
  · intro i
    exact (Finset.mem_filter.mp (show i ∈ occupied A from eq ▸ Finset.mem_univ i)).2
  · intro i j h
    have hi : i ∈ occupied A := eq ▸ Finset.mem_univ _
    have hj : j ∈ occupied A := eq ▸ Finset.mem_univ _
    exact inj hi hj h

theorem SlotConvergence.eventually_occupied {τ q D B B₀ time times residual A a φ}
    (h : @SlotConvergence τ q D time times B B₀ residual A a φ) (t : τ) (i : Fin q)
    (occ : ((a t).row i).tiles.Nonempty) :
    ∀ᶠ n in atTop, ((A (φ n) t).row i).tiles.Nonempty := by
  obtain ⟨m,X,hx,hr,_⟩ := h
  obtain ⟨I,hI⟩ := occ
  rw [hr] at hI
  obtain ⟨k,_,hp,_⟩ := mem_live.mp hI
  filter_upwards [((span_continuous.tendsto _).comp (hx t i k)).eventually_const_lt hp] with n hn
  by_cases hk : k < ((A (φ n) t).row i).tiles.card
  · exact ⟨_,slot_mem hk⟩
  · change 0 < span (slot ((A (φ n) t).row i) k) at hn
    rw [slot_of_ge (le_of_not_gt hk)] at hn
    norm_num [span] at hn

/-- At a fixed time, an arbitrarily deficient sequence cannot converge to
q occupied, pairwise different, nonzero chord values. -/
theorem used_card_lt_of_deficiency {τ q D B B₀ time times residual A a φ}
    (h : @SlotConvergence τ q D time times B B₀ residual A a φ) (t : τ)
    {ε : ℕ → ℝ} (herr : Tendsto ε atTop (𝓝 0))
    (deficit : ∀ᶠ n in atTop, DeficientAt (A (φ n) t) (ε n))
    (nonzero : ∀ i, ((a t).row i).tiles.Nonempty → (a t).value i ≠ 0) :
    (used (a t)).card < q := by
  by_contra! full
  obtain ⟨occ,inj⟩ := saturated_labels full
  have active := Filter.eventually_all.mpr (fun i => h.eventually_occupied t i (occ i))
  obtain ⟨_,_,_,_,_,proto⟩ := h
  have v i := proto t i (occ i)
  have large := Filter.eventually_all.mpr (fun i => herr.eventually_lt (v i).norm
    (norm_pos_iff.mpr (nonzero i (occ i))))
  have separate (i j : Fin q) : ∀ᶠ n in atTop, i ≠ j →
      ε n < ‖(A (φ n) t).value i-(A (φ n) t).value j‖ := by
    by_cases h : i = j
    · simp [h]
    · filter_upwards [herr.eventually_lt ((v i).sub (v j)).norm
        (norm_pos_iff.mpr (sub_ne_zero.mpr (fun he => h (inj he))))] with n hn
      exact fun _ => hn
  have all := Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (separate i))
  obtain ⟨n,ha,hb,hc,hd⟩ := (active.and (large.and (all.and deficit))).exists
  rcases hd with ⟨i,hi⟩ | ⟨i,hi⟩ | ⟨i,j,hij,hij'⟩
  · exact hi (ha i)
  · exact (hb i).not_ge hi
  · exact (hc i j hij).not_ge hij'

/-- Equality of the actual sets of intervals, allowing the finite row
labels to be reassigned independently at each time. -/
def SameTiles {q k D B t} (A : Configuration q D B t) (A' : Configuration k D B t) : Prop :=
  ∀ I, (∃ i, I ∈ (A.row i).tiles) ↔ ∃ j, I ∈ (A'.row j).tiles

theorem sameTiles_nested {q k D B B' s t}
    {A : Configuration q D B s} {C : Configuration q D B' t}
    {A' : Configuration k D B s} {C' : Configuration k D B' t}
    (s₁ : SameTiles A A') (s₂ : SameTiles C C') (nested : Nested A C) : Nested A' C' := by
  intro i I hi
  obtain ⟨l,hl⟩ := (s₁ I).mpr ⟨i,hi⟩
  obtain ⟨j,J,hJ,hc⟩ := nested l I hl
  obtain ⟨l',hl'⟩ := (s₂ J).mp ⟨j,hJ⟩
  exact ⟨l',J,hl',hc⟩

private theorem distinct_tiles {q D B t} (A : Configuration q D B t) (h₀ : 0 ∈ D)
    {i j : Fin q} (ne : i ≠ j) {I : Endpoints} (hi : I ∈ (A.row i).tiles) (hj : I ∈ (A.row j).tiles) : False := by
  have h := A.disjoint i j I I hi hj (Or.inl ne) 0 h₀
  have hp := (A.row i).positive I hi
  rcases h with h|h <;> linarith

private noncomputable def group {q k D B t} (A : Configuration q D B t)
    (tag : Fin q → Fin k) (j : Fin k) : Finset Endpoints :=
  (Finset.univ.filter fun i => tag i = j).biUnion fun i => (A.row i).tiles

private theorem mem_group {q k D B t} {A : Configuration q D B t} {tag : Fin q → Fin k}
    {j : Fin k} {I : Endpoints} : I ∈ group A tag j ↔ ∃ i, tag i = j ∧ I ∈ (A.row i).tiles := by
  simp [group]

private noncomputable def groupedPacking {q k D B t} (A : Configuration q D B t)
    (h₀ : 0 ∈ D) (tag : Fin q → Fin k) (j : Fin k) : Packing 2 where
  tiles := group A tag j
  positive := by
    intro I hI
    obtain ⟨i,_,hi⟩ := mem_group.mp hI
    exact (A.row i).positive _ hi
  within := by
    intro I hI
    obtain ⟨i,_,hi⟩ := mem_group.mp hI
    exact (A.row i).within _ hi
  disjoint := by
    intro I hI J hJ ne
    obtain ⟨i,_,hi⟩ := mem_group.mp hI
    obtain ⟨i',_,hj⟩ := mem_group.mp hJ
    have sep := A.disjoint i i' I J hi hj (Or.inr ne) 0 h₀
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases sep with h|h <;> linarith [hx.1,hx.2,hy.1,hy.2]

private theorem sum_group {q k D B t} {E : Type*} [AddCommMonoid E]
    (A : Configuration q D B t) (h₀ : 0 ∈ D) (tag : Fin q → Fin k) (f : Endpoints → E) :
    ∑ j, ∑ I ∈ group A tag j, f I = ∑ i, ∑ I ∈ (A.row i).tiles, f I := by
  classical
  have row (j : Fin k) : ∑ I ∈ group A tag j, f I =
      ∑ i ∈ Finset.univ.filter (fun i => tag i = j), ∑ I ∈ (A.row i).tiles, f I := by
    apply Finset.sum_biUnion
    intro i _ l _ ne
    exact Finset.disjoint_left.mpr (fun I hi hl => distinct_tiles A h₀ ne hi hl)
  simp_rw [row]
  exact Finset.sum_fiberwise Finset.univ tag _

/-- Merge precisely those occupied rows assigned to one new chord index.
The sums include all original intervals exactly once. -/
theorem compress_configuration {q k D B t} (A : Configuration q D B t) (h₀ : 0 ∈ D)
    (hk : 0 < k) (bound : (used A).card ≤ k) :
    ∃ A' : Configuration k D B t, SameTiles A A' := by
  classical
  let U := used A
  let code (x : U) : Fin k := Fin.castLE bound (U.equivFin x)
  have inj : Function.Injective code := by
    intro x y h
    apply U.equivFin.injective
    exact Fin.ext (congrArg (fun j : Fin k => j.val) h)
  let tag (i : Fin q) := if h : A.value i ∈ U then code ⟨_,h⟩ else ⟨0,hk⟩
  let val (j : Fin k) : Endpoints := if h : ∃ x, code x = j then h.choose.val else 0
  have tagval (i : Fin q) (hi : (A.row i).tiles.Nonempty) : val (tag i) = A.value i := by
    have u : A.value i ∈ U := used_mem hi
    let x : U := ⟨A.value i,u⟩
    have htx : tag i = code x := by simp [tag,u,x]
    rw [htx]
    have pre : ∃ y, code y = code x := ⟨x,rfl⟩
    simp only [val,dite_eq_left pre]
    exact congrArg Subtype.val (inj pre.choose_spec)
  let C : Configuration k D B t := {
    row := groupedPacking A h₀ tag
    value := val
    start := by
      intro j I hi
      obtain ⟨i,_,hi⟩ := mem_group.mp hi
      exact A.start i I hi
    short := by
      intro j I hi
      obtain ⟨i,_,hi⟩ := mem_group.mp hi
      exact A.short i I hi
    common := by
      intro j I hi
      obtain ⟨i,rfl,hI⟩ := mem_group.mp hi
      exact (A.common i I hI).trans (tagval i ⟨_,hI⟩).symm
    disjoint := by
      intro j j' I J hI hJ ne
      obtain ⟨i,rfl,hi⟩ := mem_group.mp hI
      obtain ⟨l,rfl,hl⟩ := mem_group.mp hJ
      apply A.disjoint _ _ _ _ hi hl
      exact ne.imp (fun h eq => h (congrArg tag eq)) id
    mass := (sum_group A h₀ tag span).trans A.mass
    neutral := (sum_group A h₀ tag (chord B)).trans A.neutral
  }
  refine ⟨C,fun I => ⟨?_,?_⟩⟩
  · rintro ⟨i,hi⟩
    exact ⟨tag i,mem_group.mpr ⟨i,rfl,hi⟩⟩
  · rintro ⟨j,hj⟩
    obtain ⟨i,_,hi⟩ := mem_group.mp hj
    exact ⟨i,hi⟩

/-- A common-slot limit of deficient configurations has a chain using one
fewer row at every time. Rows may be reindexed and merged differently at
different times; nesting is transported tile by tile. -/
theorem drop_in_limit {τ : Type*} {q : ℕ} (hq : 0 < q) {D : Finset ℝ} (h₀ : 0 ∈ D)
    {time : τ → ℝ} {times : ℕ → τ → ℝ} {B : ℕ → ℝ → Endpoints} {B₀ : ℝ → Endpoints}
    {A : ∀ n t, Configuration (q+1) D (B n) (times n t)} {a : ∀ t, Configuration (q+1) D B₀ (time t)}
    {φ : ℕ → ℕ} (conv : SlotConvergence A a φ) (before : τ → τ → Prop)
    (nested : ∀ s t, before s t → Nested (a s) (a t))
    (nonzero : ∀ t i, ((a t).row i).tiles.Nonempty → (a t).value i ≠ 0)
    (ε : ℕ → τ → ℝ) (hε : ∀ t, Tendsto (fun n => ε n t) atTop (𝓝 0))
    (deficit : ∀ t, ∀ᶠ n in atTop, DeficientAt (A (φ n) t) (ε n t)) :
    ∃ b : ∀ t, Configuration q D B₀ (time t), (∀ t, SameTiles (a t) (b t)) ∧
      ∀ s t, before s t → Nested (b s) (b t) := by
  have count t : (used (a t)).card ≤ q :=
    Nat.le_of_lt_succ (used_card_lt_of_deficiency conv t (hε t) (deficit t) (nonzero t))
  choose b hb using fun t => compress_configuration (a t) h₀ hq (count t)
  exact ⟨b,hb,fun s t h => sameTiles_nested (hb s) (hb t) (nested s t h)⟩

/-- No-loss compactness and row compression for the actual graded dyadic
curves. The observation times vary with n and every ordered pair only
needs to become nested eventually. -/
theorem dyadic_deficient_drop {τ : Type*} [Countable τ] {q : ℕ} (hq : 0 < q)
    (D : Finset ℝ) (h₀ : 0 ∈ D) (time : τ → ℝ) (times : ℕ → τ → ℝ)
    (htimes : ∀ t, Tendsto (fun n => times n t) atTop (𝓝 (time t)))
    (before : τ → τ → Prop) {r : ℝ → ℝ} (pieces : AffinePieces 1 r)
    {U V L : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) (hL : 0 ≤ L) (ends : r 1 = r 0)
    (positive : ∀ t ∈ Icc 0 1, 1 ≤ r t) (radBound : ∀ t ∈ Icc 0 1, |r t| ≤ U)
    (radLip : ∀ a ∈ Icc 0 1, ∀ b ∈ Icc 0 1, a ≤ b → |r b-r a| ≤ V*(b-a))
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (A : ∀ n t, Configuration (q+1) D (DyadicEqualChords.perturbed r L (N n)) (times n t))
    (nested : ∀ s t, before s t → ∀ᶠ n in atTop, Nested (A n s) (A n t))
    (ε : ℕ → τ → ℝ) (hε : ∀ t, Tendsto (fun n => ε n t) atTop (𝓝 0))
    (weak : ∀ t, ∀ᶠ n in atTop, DeficientAt (A n t) (ε n t)) :
    ∃ b : ∀ t, Configuration q D (DyadicEqualChords.background r) (time t),
      ∀ s t, before s t → Nested (b s) (b t) := by
  obtain ⟨a,φ,hφ,conv,nest⟩ := dyadic_limit_chain D h₀ time times htimes before pieces hU hV hL ends
    positive radBound radLip N hN A nested
  have nonzero t i (hi : ((a t).row i).tiles.Nonempty) : (a t).value i ≠ 0 := by
    obtain ⟨I,hI⟩ := hi
    have hw := ((a t).row i).within I hI
    have hl := ((a t).row i).positive I hI
    have hs := (a t).short i I hI
    dsimp [span] at hs
    have rad x (hx : x ∈ Icc 0 2) : 1 ≤ DyadicEqualChords.liftRadius r x := by
      rw [DyadicEqualChords.lift_eq]; exact positive _ (DyadicEqualChords.wrap_mem hx)
    have lower := radial_chord_lower (by positivity : 0 < 2*Real.pi) hl.le
      (by nlinarith only [mul_le_mul_of_nonneg_left hs Real.pi_pos.le])
      (rad _ ⟨hw.1,hl.le.trans hw.2⟩) (rad _ ⟨hw.1.trans hl.le,hw.2⟩)
    rw [← (a t).common _ _ hI]
    exact norm_pos_iff.mp ((mul_pos (by positivity) (sub_pos.mpr hl)).trans_le lower)
  obtain ⟨b,_,hb⟩ := drop_in_limit hq h₀ conv before nest nonzero (fun n => ε (φ n))
    (fun t => (hε t).comp hφ.tendsto_atTop) (fun t => hφ.tendsto_atTop.eventually (weak t))
  exact ⟨b,hb⟩

/-- If every fixed scale eventually admits a local witness, choose one
witness at every index with vanishing scale. Only the finitely many initial
indices before the first witness may use the fallback point. -/
theorem shrinking_observations {S : Type*} (time : S → ℝ) (t : S) (p : ℕ → S → ℝ → Prop)
    (near : ∀ ε > 0, ∀ᶠ n in atTop, ∃ s, |time s-time t| ≤ ε ∧ p n s ε) :
    ∃ (u : ℕ → S) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) ∧
      Tendsto (fun n => time (u n)) atTop (𝓝 (time t)) ∧ ∀ᶠ n in atTop, p n (u n) (ε n) := by
  classical
  let e (j : ℕ) := (1:ℝ)/(j+1)
  let allowed (n j : ℕ) := ∃ s, |time s-time t| ≤ e j ∧ p n s (e j)
  let Sₙ n := (Finset.range (n+1)).filter (allowed n)
  let r n := if h : (Sₙ n).Nonempty then (Sₙ n).max' h else 0
  have allow j : ∀ᶠ n in atTop, allowed n j := near (e j) (by dsimp [e]; positivity)
  have lim : Tendsto r atTop atTop := by
    apply tendsto_atTop.mpr
    intro j
    filter_upwards [eventually_ge_atTop j,allow j] with n hn h
    have hj : j ∈ Sₙ n := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),h⟩
    have ne : (Sₙ n).Nonempty := ⟨j,hj⟩
    simpa [r,ne] using (Sₙ n).le_max' j hj
  have ok : ∀ᶠ n in atTop, allowed n (r n) := by
    filter_upwards [allow 0] with n h
    have ne : (Sₙ n).Nonempty := ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),h⟩⟩
    have last := (Finset.mem_filter.mp ((Sₙ n).max'_mem ne)).2
    simpa [r,ne] using last
  let u n := if h : allowed n (r n) then h.choose else t
  have spec : ∀ᶠ n in atTop, |time (u n)-time t| ≤ e (r n) ∧ p n (u n) (e (r n)) := by
    filter_upwards [ok] with n h
    simpa [u,h] using h.choose_spec
  have he : Tendsto (fun n => e (r n)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp lim
  refine ⟨u,_,he,?_,spec.mono (fun _ h => h.2)⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall (fun n => dist_nonneg)) (spec.mono ?_)
  exact fun n h => by simpa [Real.dist_eq] using h.1

/-- The deficiency form of the geometric induction step, ready for the
uniform robust-window contradiction. The finite choices are made separately
for each rational time; convergence to two distinct times enforces the
correct order eventually for that pair. -/
theorem dyadic_drop_of_dense_deficiency {τ : Type*} [Countable τ] {q : ℕ} (hq : 0 < q)
    (D : Finset ℝ) (h₀ : 0 ∈ D) (time : τ → ℝ) {r : ℝ → ℝ} (pieces : AffinePieces 1 r)
    {U V L : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) (hL : 0 ≤ L) (ends : r 1 = r 0)
    (positive : ∀ x ∈ Icc 0 1, 1 ≤ r x) (radBound : ∀ x ∈ Icc 0 1, |r x| ≤ U)
    (radLip : ∀ a ∈ Icc 0 1, ∀ b ∈ Icc 0 1, a ≤ b → |r b-r a| ≤ V*(b-a))
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (A : ∀ n t, Configuration (q+1) D (DyadicEqualChords.perturbed r L (N n)) (time t))
    (nested : ∀ n s t, time s < time t → Nested (A n s) (A n t))
    (near : ∀ t ε, 0 < ε → ∀ᶠ n in atTop, ∃ s, |time s-time t| ≤ ε ∧ DeficientAt (A n s) ε) :
    ∃ a : ∀ t, Configuration q D (DyadicEqualChords.background r) (time t),
      ∀ s t, time s < time t → Nested (a s) (a t) := by
  choose u ε he hu weak using fun t =>
    shrinking_observations time t (fun n s e => DeficientAt (A n s) e) (near t)
  exact dyadic_deficient_drop hq D h₀ time (fun n t => time (u t n)) hu (fun s t => time s < time t)
    pieces hU hV hL ends positive radBound radLip N hN (fun n t => A n (u t n))
    (fun s t st => ((hu s).eventually_lt (hu t) st).mono (fun n h => nested n _ _ h))
    (fun n t => ε t n) he weak

end Marsh.TypedCompactness

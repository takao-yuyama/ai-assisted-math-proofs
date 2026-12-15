import Marsh.TypedCompactness
import Marsh.TileSweepWindow
import Marsh.SaturatedWindow
import Marsh.GeometrySetup

/-!
# Stable windows in bands of separated chord types

The original snapshots are provided at rational times. Descendants are
tracked using integer lifts on the parameter circle. Multiple old tiles
can merge, while every late tile in a sufficiently short robust band must
have an ancestor. Constancy of the tile count makes tracking bijective.
-/

namespace Marsh.RobustWindow

open Marsh.TypedCompactness Marsh.EqualChordMass Finset MeasureTheory

noncomputable def shifts : Finset ℝ := {-1,0,1}
abbrev Snap (q : ℕ) (Γ : ℝ → Endpoints) (t : ℝ) := Configuration q shifts Γ t
abbrev Tile {q Γ t} (C : Snap q Γ t) := (i : Fin q) × ↥(C.row i).tiles
abbrev box {q Γ t} {C : Snap q Γ t} (i : Tile C) : Endpoints := i.2.val

def Robust {q Γ t} (C : Snap q Γ t) (δ : ℝ) : Prop :=
  (∀ i, (C.row i).tiles.Nonempty) ∧ (∀ i, δ ≤ ‖C.value i‖) ∧
    ∀ i j, i ≠ j → δ ≤ ‖C.value i - C.value j‖

theorem sum_tiles {q Γ t} (C : Snap q Γ t) {V : Type*} [AddCommMonoid V] (f : Endpoints → V) :
    ∑ j : Tile C, f (box j) = ∑ i, ∑ I ∈ (C.row i).tiles, f I := by
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  exact fun i _ => sum_coe_sort (C.row i).tiles f

theorem sum_spans {q Γ t} (C : Snap q Γ t) : ∑ j : Tile C, span (box j) = t :=
  (sum_tiles C span).trans C.mass

theorem sum_chords {q Γ t} (C : Snap q Γ t) : ∑ j : Tile C, chord Γ (box j) = 0 :=
  (sum_tiles C (chord Γ)).trans C.neutral

theorem positive {q Γ t} {C : Snap q Γ t} (i : Tile C) : (box i).1 < (box i).2 :=
  (C.row i.1).positive _ i.2.property

theorem tile_ne {q Γ t} {C : Snap q Γ t} {i j : Tile C} (h : i ≠ j) :
    i.1 ≠ j.1 ∨ box i ≠ box j := by
  contrapose! h
  obtain ⟨i,x⟩ := i
  obtain ⟨j,y⟩ := j
  obtain ⟨rfl,hxy⟩ := h
  have : x = y := Subtype.ext hxy
  cases this
  rfl

/-- All integral shifts are covered. Shifts of magnitude at least two
are separated by the given domains of the two real lifts. -/
theorem sep_int {q Γ t} {C : Snap q Γ t} {i j : Tile C} (hne : i ≠ j) (k : ℤ) :
    (box i).2 + k ≤ (box j).1 ∨ (box j).2 ≤ (box i).1 + k := by
  have hi := (C.row i.1).within _ i.2.property
  have hj := (C.row j.1).within _ j.2.property
  by_cases hk₀ : k ≤ -2
  · have h : (k:ℝ) ≤ -2 := by exact_mod_cast hk₀
    exact Or.inl (by linarith [hi.2, hj.1])
  by_cases hk₁ : 2 ≤ k
  · have h : (2:ℝ) ≤ k := by exact_mod_cast hk₁
    exact Or.inr (by linarith [hi.1, hj.2])
  apply C.disjoint i.1 j.1 _ _ i.2.property j.2.property (tile_ne hne)
  have h : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  rcases h with rfl | rfl | rfl <;> simp [shifts]

/-- A later tile holds one integral translate of the earlier interval. -/
def Holds (I J : Endpoints) (k : ℤ) : Prop := J.1 ≤ I.1+k ∧ I.2+k ≤ J.2

theorem Holds.comp {I J K : Endpoints} {k l : ℤ} (ij : Holds I J k) (jk : Holds J K l) :
    Holds I K (k+l) := by
  dsimp [Holds] at *
  push_cast
  exact ⟨by linarith [ij.1,jk.1],by linarith [ij.2,jk.2]⟩

theorem holds_of_contains {I J : Endpoints} (h : Contains shifts I J) :
    ∃ k : ℤ, Holds I J k := by
  obtain ⟨d,hd,hl,hr⟩ := h
  simp only [shifts,mem_insert,mem_singleton] at hd
  rcases hd with rfl | rfl | rfl
  · exact ⟨-1,by simpa [Holds] using And.intro hl hr⟩
  · exact ⟨0,by simpa [Holds] using And.intro hl hr⟩
  · exact ⟨1,by simpa [Holds] using And.intro hl hr⟩

theorem unique_target {q Γ t} {C : Snap q Γ t} {I : Endpoints} (hI : I.1 < I.2)
    {j l : Tile C} {m k : ℤ} (hm : Holds I (box j) m) (hk : Holds I (box l) k) : j = l := by
  by_contra ne
  rcases sep_int ne (k-m) with h | h <;> push_cast at h <;>
    linarith [hm.1,hm.2,hk.1,hk.2]

theorem unique_shift {q Γ t} {C : Snap q Γ t} {I : Endpoints} (hI : I.1 < I.2)
    {j : Tile C} {m k : ℤ} (hm : Holds I (box j) m) (hk : Holds I (box j) k) : m = k := by
  have short := C.short _ _ j.2.property
  dsimp [span] at short
  by_contra ne
  rcases lt_or_gt_of_ne ne with lt | lt
  · have h : (m:ℝ)+1 ≤ k := by exact_mod_cast (show m+1 ≤ k by omega)
    linarith [hm.1,hk.2]
  · have h : (k:ℝ)+1 ≤ m := by exact_mod_cast (show k+1 ≤ m by omega)
    linarith [hk.1,hm.2]

structure Transition {q Γ s t} (C : Snap q Γ s) (D : Snap q Γ t) where
  dest : Tile C → Tile D
  shift : Tile C → ℤ
  holds : ∀ i, Holds (box i) (box (dest i)) (shift i)

noncomputable def transition {q Γ s t} {C : Snap q Γ s} {D : Snap q Γ t}
    (nested : Nested C D) : Transition C D := by
  classical
  have h (i : Tile C) : ∃ (j : Tile D) (k : ℤ), Holds (box i) (box j) k := by
    obtain ⟨j,J,hJ,cont⟩ := nested _ _ i.2.property
    obtain ⟨k,hk⟩ := holds_of_contains cont
    exact ⟨⟨j,J,hJ⟩,k,hk⟩
  choose dest shift holds using h
  exact ⟨dest,shift,holds⟩

theorem compose_dest {q Γ r s t} {C : Snap q Γ r} {D : Snap q Γ s} {F : Snap q Γ t}
    (h : Transition C D) (k : Transition D F) (g : Transition C F) (i : Tile C) :
    k.dest (h.dest i) = g.dest i :=
  unique_target (positive i) ((h.holds i).comp (k.holds _)) (g.holds i)

theorem compose_shift {q Γ r s t} {C : Snap q Γ r} {D : Snap q Γ s} {F : Snap q Γ t}
    (h : Transition C D) (k : Transition D F) (g : Transition C F) (i : Tile C) :
    h.shift i + k.shift (h.dest i) = g.shift i := by
  have hh := (h.holds i).comp (k.holds _)
  rw [compose_dest h k g i] at hh
  exact unique_shift (positive i) hh (g.holds i)

/-- The total length of any finite disjoint collection of lifted intervals
inside one real interval is at most the length of the container. -/
theorem packed_in_interval {ι : Type*} (S : Finset ι) (l r : ι → ℝ) {a b : ℝ} (hab : a ≤ b)
    (bounds : ∀ i ∈ S, a ≤ l i ∧ l i ≤ r i ∧ r i ≤ b)
    (sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → r i ≤ l j ∨ r j ≤ l i) :
    (∑ i ∈ S, (r i-l i)) ≤ b-a := by
  have ds : (S : Set ι).PairwiseDisjoint (fun i => Set.Ioo (l i) (r i)) := by
    intro i hi j hj ne
    rw [Function.onFun, Set.Ioo_disjoint_Ioo]
    rcases sep i hi j hj ne with h | h
    · exact (min_le_left ..).trans (h.trans (le_max_right ..))
    · exact (min_le_right ..).trans (h.trans (le_max_left ..))
  have sub : (⋃ i ∈ S, Set.Ioo (l i) (r i)) ⊆ Set.Ioo a b := by
    intro x hx
    obtain ⟨i, hi, hx⟩ : ∃ i ∈ S, x ∈ Set.Ioo (l i) (r i) := by
      simpa only [Set.mem_iUnion,exists_prop] using hx
    exact ⟨(bounds i hi).1.trans_lt hx.1, hx.2.trans_le (bounds i hi).2.2⟩
  calc
    _ = volume.real (⋃ i ∈ S, Set.Ioo (l i) (r i)) := by
      rw [measureReal_biUnion_finset ds (fun _ _ => measurableSet_Ioo) (fun _ _ => measure_Ioo_lt_top.ne)]
      exact sum_congr rfl fun i hi => (Real.volume_real_Ioo_of_le (bounds i hi).2.1).symm
    _ ≤ volume.real (Set.Ioo a b) := measureReal_mono sub measure_Ioo_lt_top.ne
    _ = _ := Real.volume_real_Ioo_of_le hab

noncomputable def load {q Γ s t} {C : Snap q Γ s} {D : Snap q Γ t}
    (h : Transition C D) (j : Tile D) : ℝ := by
  classical
  exact ∑ i ∈ univ.filter (fun i => h.dest i = j), span (box i)

theorem load_le {q Γ s t} {C : Snap q Γ s} {D : Snap q Γ t} (h : Transition C D) (j : Tile D) :
    load h j ≤ span (box j) := by
  classical
  let S := univ.filter fun i => h.dest i = j
  let l (i : Tile C) := (box i).1+h.shift i
  let r (i : Tile C) := (box i).2+h.shift i
  have bounds (i : Tile C) (hi : i ∈ S) :
      (box j).1 ≤ l i ∧ l i ≤ r i ∧ r i ≤ (box j).2 := by
    have hold := h.holds i
    rw [(mem_filter.mp hi).2] at hold
    exact ⟨hold.1, by dsimp [l,r]; linarith [positive i], hold.2⟩
  have sep (i : Tile C) (_ : i ∈ S) (k : Tile C) (_ : k ∈ S) (ne : i ≠ k) :
      r i ≤ l k ∨ r k ≤ l i := by
    rcases sep_int ne (h.shift i-h.shift k) with hh | hh <;> push_cast at hh
    · left; dsimp [l,r]; linarith
    · right; dsimp [l,r]; linarith
  have cap := packed_in_interval S l r (positive j).le bounds sep
  simpa [l,r,load,S,span] using cap

theorem missing_span_le {q Γ s t} {C : Snap q Γ s} {D : Snap q Γ t} (h : Transition C D)
    (j : Tile D) (missing : ∀ i, h.dest i ≠ j) : span (box j) ≤ t-s := by
  classical
  have hl : (∑ k, load h k) = s := (sum_fiberwise univ h.dest (fun i => span (box i))).trans (sum_spans C)
  have hj : load h j = 0 := by simp [load,missing]
  have one := single_le_sum (s := (univ : Finset (Tile D))) (f := fun k => span (box k)-load h k)
    (fun k _ => sub_nonneg.mpr (load_le h k)) (mem_univ j)
  rwa [hj,sub_zero,sum_sub_distrib,sum_spans D,hl] at one

theorem no_birth {q Γ s t} {C : Snap q Γ s} {D : Snap q Γ t} (h : Transition C D)
    (long : ∀ j : Tile D, t-s < span (box j)) : Function.Surjective h.dest := by
  intro j
  by_contra! missing
  exact (long j).not_ge (missing_span_le h j missing)

#print axioms no_birth

/-- A short robust band has a uniform bound on the number of real tiles,
even though its initial definition bounds only the number of chord types. -/
theorem robust_card {q Γ t} (C : Snap q Γ t) {δ A : ℝ} (h : Robust C δ)
    (lip : ∀ x y, ‖Γ x-Γ y‖ ≤ A*|x-y|) :
    (Fintype.card (Tile C):ℝ)*δ ≤ A*t := by
  have len (i : Tile C) : δ ≤ A*span (box i) := by
    have val := h.2.1 i.1
    rw [← C.common _ _ i.2.property] at val
    exact val.trans (by simpa [chord,span,abs_of_nonneg (sub_nonneg.mpr (positive i).le)] using
      (lip (box i).2 (box i).1))
  simpa [← mul_sum, sum_spans] using
    (sum_le_sum (s := (univ : Finset (Tile C))) (fun i _ => len i))

theorem robust_no_birth {q Γ s t} {C : Snap q Γ s} {D : Snap q Γ t}
    (h : Transition C D) {δ A : ℝ} (rob : Robust D δ) (hA : 0 ≤ A)
    (lip : ∀ x y, ‖Γ x-Γ y‖ ≤ A*|x-y|) (small : A*(t-s) < δ) : Function.Surjective h.dest := by
  apply no_birth h
  intro j
  have val := rob.2.1 j.1
  rw [← D.common _ _ j.2.property] at val
  have len : δ ≤ A*span (box j) := val.trans
    (by simpa [chord,span,abs_of_nonneg (sub_nonneg.mpr (positive j).le)] using (lip (box j).2 (box j).1))
  by_contra! H
  linarith [mul_le_mul_of_nonneg_left H hA]

theorem growth_le {q Γ s t} {C : Snap q Γ s} {D : Snap q Γ t} (h : Transition C D)
    (bij : Function.Bijective h.dest) (i : Tile C) :
    span (box (h.dest i)) - span (box i) ≤ t-s := by
  let e := Equiv.ofBijective h.dest bij
  have all (j : Tile C) : 0 ≤ span (box (h.dest j)) - span (box j) := by
    have hold := h.holds j
    dsimp [span]
    linarith [hold.1,hold.2]
  have cap := single_le_sum (s := (univ : Finset (Tile C))) (fun j _ => all j) (mem_univ i)
  rw [sum_sub_distrib, sum_spans C] at cap
  have ht : (∑ j : Tile C, span (box (h.dest j))) = t :=
    (e.sum_comp (fun k => span (box k))).trans (sum_spans D)
  rwa [ht] at cap

abbrev rationalTimes (a b : ℚ) := Set.Icc a b

structure Band (q : ℕ) (Γ : ℝ → Endpoints) (a b : ℚ) where
  snap : ∀ t : rationalTimes a b, Snap q Γ ((t.val:ℚ):ℝ)
  nested : ∀ s t : rationalTimes a b, s < t → Nested (snap s) (snap t)

namespace Band

variable {q Γ} {a b : ℚ} (B : Band q Γ a b)

noncomputable def link (s t : rationalTimes a b) (hst : s ≤ t) : Transition (B.snap s) (B.snap t) := by
  by_cases h : s < t
  · exact transition (B.nested s t h)
  · obtain rfl : s = t := le_antisymm hst (le_of_not_gt h)
    exact ⟨id,fun _ => 0,fun _ => by simp [Holds]⟩

def count (t : rationalTimes a b) := Fintype.card (Tile (B.snap t))

theorem count_antitone {A δ : ℝ} (hA : 0 ≤ A) (rob : ∀ t, Robust (B.snap t) δ)
    (lip : ∀ x y, ‖Γ x-Γ y‖ ≤ A*|x-y|) (small : A*((b:ℝ)-a) < δ) : Antitone B.count := by
  intro s t hst
  apply Fintype.card_le_of_surjective (B.link s t hst).dest
  apply robust_no_birth _ (rob t) hA lip
  have hs : (a:ℝ) ≤ (s.val:ℝ) := by exact_mod_cast s.property.1
  have ht : (t.val:ℝ) ≤ b := by exact_mod_cast t.property.2
  exact (mul_le_mul_of_nonneg_left (by linarith : (t.val:ℝ)-s.val ≤ b-a) hA).trans_lt small

theorem count_upper {A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ) (rob : ∀ t, Robust (B.snap t) δ)
    (lip : ∀ x y, ‖Γ x-Γ y‖ ≤ A*|x-y|) (t : rationalTimes a b) :
    B.count t ≤ ⌈A*(b:ℝ)/δ⌉₊ := by
  have ht : (t.val:ℝ) ≤ b := by exact_mod_cast t.property.2
  have cap : (B.count t:ℝ) ≤ A*(b:ℝ)/δ :=
    (le_div_iff₀ hδ).mpr ((robust_card _ (rob t) lip).trans (mul_le_mul_of_nonneg_left ht hA))
  exact_mod_cast cap.trans (Nat.le_ceil _)

end Band

private theorem equal_step (f : ℕ → ℕ) (K : ℕ) (top : f 0 ≤ K) (anti : Antitone f) :
    ∃ j < K+1, f j = f (j+1) := by
  by_contra! bad
  have bound (j : ℕ) (hj : j ≤ K+1) : f j+j ≤ f 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      have less : f (j+1) < f j := lt_of_le_of_ne (anti (Nat.le_succ _)) (bad j (by omega)).symm
      have := ih (by omega)
      omega
  have := bound (K+1) le_rfl
  omega

/-- A uniform rational subwindow of constant tile count can be selected on
the `K+1`-fold equal subdivision. -/
theorem constant_count_window {a b : ℚ} (hab : a < b) (K : ℕ) (f : rationalTimes a b → ℕ)
    (anti : Antitone f) (top : ∀ t, f t ≤ K) :
    ∃ u v : rationalTimes a b, u < v ∧ v.val-u.val = (b-a)/((K:ℚ)+1) ∧
      ∀ t, u ≤ t → t ≤ v → f t = f u := by
  let δ := (b-a)/((K:ℚ)+1)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hab) (by positivity)
  let grid (j : ℕ) := a + (min j (K+1):ℕ)*δ
  have gmono : Monotone grid := fun i j hij => add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_min_right (K+1) hij) hδ.le)
  have finish : a + ((K+1:ℕ):ℚ)*δ = b := by
    dsimp [δ]
    push_cast
    field_simp
    ring
  have inside (j : ℕ) : grid j ∈ Set.Icc a b := by
    constructor
    · exact le_add_of_nonneg_right (by positivity)
    · rw [← finish]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (min_le_right j (K+1))) hδ.le)
  let T (j : ℕ) : rationalTimes a b := ⟨grid j,inside j⟩
  have Tmono : Monotone T := fun _ _ hij => gmono hij
  obtain ⟨j,hj,eq⟩ := equal_step (fun k => f (T k)) K (top _) (anti.comp_monotone Tmono)
  have width : (T (j+1)).val-(T j).val = δ := by
    simp only [T,grid,min_eq_left hj.le,min_eq_left (show j+1 ≤ K+1 from hj), Nat.cast_add,Nat.cast_one]
    ring
  refine ⟨T j,T (j+1),by change grid j < grid (j+1); exact sub_pos.mp (hδ.trans_eq width.symm),width,?_⟩
  intro t hu hv
  exact le_antisymm (anti hu) (eq ▸ anti hv)

abbrev realTime {a b : ℚ} (t : rationalTimes a b) : ℝ := (t.val:ℝ)

def intoReal {a b : ℚ} (t : rationalTimes a b) : Set.Icc (a:ℝ) (b:ℝ) :=
  ⟨realTime t, ⟨by exact_mod_cast t.property.1,by exact_mod_cast t.property.2⟩⟩

theorem dense_times {a b : ℚ} (hab : a ≤ b) : DenseRange (@intoReal a b) := by
  apply Metric.denseRange_iff.mpr
  intro x ε hε
  by_cases h : x.val = (b:ℝ)
  · refine ⟨⟨b,hab,le_rfl⟩,?_⟩
    have eq : x = intoReal (⟨b,hab,le_rfl⟩ : rationalTimes a b) := Subtype.ext h
    simpa only [eq,dist_self] using hε
  · have hxb : x.val < (b:ℝ) := lt_of_le_of_ne x.property.2 h
    obtain ⟨r,hxr,hr⟩ := exists_rat_btwn (lt_min hxb (by linarith : x.val < x.val+ε))
    have har : (a:ℝ) ≤ (r:ℝ) := x.property.1.trans hxr.le
    have hrb := hr.trans_le (min_le_left (b:ℝ) (x.val+ε))
    let t : rationalTimes a b := ⟨r,by exact_mod_cast har,by exact_mod_cast hrb.le⟩
    refine ⟨t,?_⟩
    change |x.val-(r:ℝ)| < ε
    rw [abs_of_nonpos (sub_nonpos.mpr hxr.le)]
    linarith [hr.trans_le (min_le_right (b:ℝ) (x.val+ε))]

theorem extend_closed {a b : ℚ} (hab : a ≤ b) {P : ℝ → Prop}
    (closed : IsClosed {t | P t}) (rational : ∀ t : rationalTimes a b, P (realTime t)) :
    ∀ t ∈ Set.Icc (a:ℝ) (b:ℝ), P t := by
  intro t ht
  exact (dense_times hab).induction_on (p := fun z => P z.val) (⟨t,ht⟩ : Set.Icc (a:ℝ) (b:ℝ))
    (closed.preimage continuous_subtype_val) rational

theorem extend_mono {a b : ℚ} (hab : a ≤ b) (F : ℝ → ℝ) (cont : Continuous F)
    (rat : ∀ s t : rationalTimes a b, s ≤ t → F (realTime s) ≤ F (realTime t)) :
    MonotoneOn F (Set.Icc (a:ℝ) (b:ℝ)) := by
  let D := Set.Icc (a:ℝ) (b:ℝ)
  have closed : IsClosed {z : D × D | z.2.val ≤ z.1.val ∨ F z.1.val ≤ F z.2.val} :=
    (isClosed_le (continuous_subtype_val.comp continuous_snd) (continuous_subtype_val.comp continuous_fst)).union
      (isClosed_le (cont.comp (continuous_subtype_val.comp continuous_fst))
        (cont.comp (continuous_subtype_val.comp continuous_snd)))
  have rational (s t : rationalTimes a b) : realTime t ≤ realTime s ∨ F (realTime s) ≤ F (realTime t) := by
    rcases le_total s t with h | h
    · exact Or.inr (rat _ _ h)
    · exact Or.inl (by exact_mod_cast h)
  intro s hs t ht st
  rcases eq_or_lt_of_le st with rfl | st
  · rfl
  have both := (dense_times hab).induction_on₂
    (p := fun (s t : D) => t.val ≤ s.val ∨ F s.val ≤ F t.val) closed rational (⟨s,hs⟩:D) ⟨t,ht⟩
  exact both.resolve_left st.not_ge

theorem extend_anti {a b : ℚ} (hab : a ≤ b) (F : ℝ → ℝ) (cont : Continuous F)
    (rat : ∀ s t : rationalTimes a b, s ≤ t → F (realTime t) ≤ F (realTime s)) :
    AntitoneOn F (Set.Icc (a:ℝ) (b:ℝ)) := by
  have mono := extend_mono hab (fun x => -F x) cont.neg (fun s t h => neg_le_neg (rat s t h))
  exact fun _ hs _ ht hst => neg_le_neg_iff.mp (mono hs ht hst)

/-- Real extension of a scalar rational-time clock; it preserves its values
at all rational times including both endpoints. -/
theorem extend_clock {a b : ℚ} (f : rationalTimes a b → ℝ)
    (lip : ∀ s t, |f s-f t| ≤ |realTime s-realTime t|) :
    ∃ F : ℝ → ℝ, LipschitzWith 1 F ∧ ∀ t, F (realTime t) = f t := by
  classical
  have inj : Function.Injective (@realTime a b) := fun _ _ eq => Subtype.ext (Rat.cast_injective eq)
  let g := Function.extend (@realTime a b) f (fun _ => 0)
  have atRat (t : rationalTimes a b) : g (realTime t) = f t := inj.extend_apply ..
  have glip : LipschitzOnWith 1 g (Set.range (@realTime a b)) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩
    simpa only [atRat,Real.dist_eq,NNReal.coe_one,one_mul] using lip s t
  obtain ⟨F,hF,agree⟩ := glip.extend_real
  exact ⟨F,hF,fun t => (agree (Set.mem_range_self t)).symm.trans (atRat t)⟩

def firstTime {a b : ℚ} (hab : a ≤ b) : rationalTimes a b := ⟨a,le_rfl,hab⟩
def lastTime {a b : ℚ} (hab : a ≤ b) : rationalTimes a b := ⟨b,hab,le_rfl⟩

namespace Band

variable {q Γ} {a b : ℚ} (B : Band q Γ a b) (hab : a ≤ b)

noncomputable def fromStart (t : rationalTimes a b) := B.link (firstTime hab) t t.property.1

noncomputable def aligned (i : Tile (B.snap (firstTime hab))) (t : rationalTimes a b) : Endpoints :=
  let h := B.fromStart hab t
  ((box (h.dest i)).1-h.shift i, (box (h.dest i)).2-h.shift i)

theorem anchor_self (i : Tile (B.snap (firstTime hab))) :
    (B.fromStart hab (firstTime hab)).dest i = i :=
  unique_target (positive i) ((B.fromStart hab _).holds i) (show Holds (box i) (box i) 0 by simp [Holds])

theorem aligned_span (i : Tile (B.snap (firstTime hab))) (t : rationalTimes a b) :
    span (B.aligned hab i t) = span (box ((B.fromStart hab t).dest i)) := by simp [span,aligned]

theorem aligned_chord (periodic : Function.Periodic Γ 1)
    (i : Tile (B.snap (firstTime hab))) (t : rationalTimes a b) :
    chord Γ (B.aligned hab i t) = chord Γ (box ((B.fromStart hab t).dest i)) := by
  have eqv (x : ℝ) (k : ℤ) : Γ (x-k) = Γ x := by simpa using (periodic.sub_int_mul_eq (x:=x) k)
  simp [chord,aligned,eqv]

theorem aligned_mono (i : Tile (B.snap (firstTime hab))) {s t : rationalTimes a b} (hst : s ≤ t) :
    (B.aligned hab i t).1 ≤ (B.aligned hab i s).1 ∧ (B.aligned hab i s).2 ≤ (B.aligned hab i t).2 := by
  let h := B.fromStart hab s
  let k := B.link s t hst
  let g := B.fromStart hab t
  have eq := compose_dest h k g i
  have off := compose_shift h k g i
  have inside := k.holds (h.dest i)
  rw [eq] at inside
  have offr : (g.shift i:ℝ) = h.shift i + (k.shift (h.dest i):ℝ) := by exact_mod_cast off.symm
  change (box (g.dest i)).1 - g.shift i ≤ (box (h.dest i)).1 - h.shift i ∧
    (box (h.dest i)).2-h.shift i ≤ (box (g.dest i)).2-g.shift i
  exact ⟨by linarith [inside.1],by linarith [inside.2]⟩

theorem aligned_growth (i : Tile (B.snap (firstTime hab))) {s t : rationalTimes a b} (hst : s ≤ t)
    (bij : Function.Bijective (B.link s t hst).dest) :
    span (B.aligned hab i t)-span (B.aligned hab i s) ≤ realTime t-realTime s := by
  have bound := growth_le (B.link s t hst) bij ((B.fromStart hab s).dest i)
  rw [compose_dest (B.fromStart hab s) (B.link s t hst) (B.fromStart hab t) i] at bound
  simpa [aligned_span] using bound

theorem aligned_clock_lip (i : Tile (B.snap (firstTime hab)))
    (bij : ∀ s t (h : s ≤ t), Function.Bijective (B.link s t h).dest) (s t : rationalTimes a b) :
    |(B.aligned hab i s).1-(B.aligned hab i t).1| ≤ |realTime s-realTime t| ∧
    |(B.aligned hab i s).2-(B.aligned hab i t).2| ≤ |realTime s-realTime t| := by
  have forward (s t : rationalTimes a b) (h : s ≤ t) :
      |(B.aligned hab i s).1-(B.aligned hab i t).1| ≤ |realTime s-realTime t| ∧
      |(B.aligned hab i s).2-(B.aligned hab i t).2| ≤ |realTime s-realTime t| := by
    have hm := B.aligned_mono hab i h
    have hg := B.aligned_growth hab i h (bij _ _ h)
    have hst : realTime s ≤ realTime t := by exact_mod_cast h
    dsimp [span] at hg
    rw [abs_of_nonneg (sub_nonneg.mpr hm.1),abs_of_nonpos (sub_nonpos.mpr hm.2),
      abs_of_nonpos (sub_nonpos.mpr hst)]
    exact ⟨by linarith [hm.2],by linarith [hm.1]⟩
  rcases le_total s t with h | h
  · exact forward s t h
  · simpa only [abs_sub_comm] using forward t s h

theorem aligned_chord_change {A : ℝ} (hA : 0 ≤ A) (lip : ∀ x y, ‖Γ x-Γ y‖ ≤ A*|x-y|)
    (i : Tile (B.snap (firstTime hab))) {s t : rationalTimes a b} (hst : s ≤ t)
    (bij : Function.Bijective (B.link s t hst).dest) :
    ‖chord Γ (B.aligned hab i t)-chord Γ (B.aligned hab i s)‖ ≤ A*(realTime t-realTime s) := by
  let I := B.aligned hab i s
  let J := B.aligned hab i t
  have grow := B.aligned_growth hab i hst bij
  have order : J.1 ≤ I.1 ∧ I.2 ≤ J.2 := B.aligned_mono hab i hst
  have h₁ : ‖Γ J.2-Γ I.2‖ ≤ A*(J.2-I.2) := by
    simpa only [abs_of_nonneg (sub_nonneg.mpr order.2)] using lip J.2 I.2
  have h₂ : ‖Γ I.1-Γ J.1‖ ≤ A*(I.1-J.1) := by
    simpa only [abs_of_nonneg (sub_nonneg.mpr order.1)] using lip I.1 J.1
  have eq : chord Γ J-chord Γ I = (Γ J.2-Γ I.2)+(Γ I.1-Γ J.1) := by unfold chord; abel
  change ‖chord Γ J - chord Γ I‖ ≤ _
  rw [eq]
  calc
    _ ≤ _ := norm_add_le _ _
    _ ≤ A*(J.2-I.2)+A*(I.1-J.1) := add_le_add h₁ h₂
    _ = A*(span J-span I) := by unfold span; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left grow hA

theorem aligned_fixed_class {A δ : ℝ} (hA : 0 ≤ A) (lip : ∀ x y, ‖Γ x-Γ y‖ ≤ A*|x-y|)
    (periodic : Function.Periodic Γ 1) (rob : Robust (B.snap (firstTime hab)) δ)
    (small : 2*(A*((b:ℝ)-a)) < δ)
    (bij : ∀ s t (h : s ≤ t), Function.Bijective (B.link s t h).dest)
    (t : rationalTimes a b) (i j : Tile (B.snap (firstTime hab))) (same : i.1 = j.1) :
    chord Γ (B.aligned hab i t) = chord Γ (B.aligned hab j t) := by
  classical
  let S := B.snap (firstTime hab)
  let ε := A*((b:ℝ)-a)
  let val (i : Tile S) := chord Γ (B.aligned hab i t)
  let values := univ.image (B.snap t).value
  let anchor (k : Fin q) : Tile S := ⟨k,(rob.1 k).choose,(rob.1 k).choose_spec⟩
  have present (i : Tile S) : val i ∈ values := by
    have h := (B.snap t).common _ _ ((B.fromStart hab t).dest i).2.property
    rw [show val i = _ from B.aligned_chord hab periodic i t,h]
    exact mem_image_of_mem _ (mem_univ _)
  have close (i : Tile S) : dist (S.value i.1) (val i) ≤ ε := by
    have old : chord Γ (B.aligned hab i (firstTime hab)) = S.value i.1 := by
      rw [B.aligned_chord hab periodic,B.anchor_self]
      exact S.common _ _ i.2.property
    rw [dist_comm,dist_eq_norm,← old]
    have hg := B.aligned_chord_change hab hA lip i (s := firstTime hab) (t := t)
      t.property.1 (bij (firstTime hab) t t.property.1)
    have ht : realTime t ≤ b := by exact_mod_cast t.property.2
    exact hg.trans (mul_le_mul_of_nonneg_left (by change realTime t - a ≤ (b:ℝ)-a; linarith) hA)
  have sep (k l : Fin q) (hkl : k ≠ l) : 2*ε < dist (S.value k) (S.value l) := by
    rw [dist_eq_norm]
    exact small.trans_le (rob.2.2 k l hkl)
  have card : values.card ≤ Fintype.card (Fin q) := card_image_le.trans_eq card_univ
  have sat := (Marsh.SaturatedWindow.saturated_chords values S.value (fun k => val (anchor k)) ε
    sep (fun k => close (anchor k)) (fun k => present (anchor k)) card).2
  exact (sat i.1 (val i) (present i) (close i)).trans
    (by rw [same]; exact (sat j.1 (val j) (present j) (close j)).symm)

open Marsh.TileSweepWindow

/-- On a constant-cardinality band, outward rational clocks extend to
genuine real-time tiles with exactly the same chord equalities and mass. -/
theorem stable_of_bijective {A δ : ℝ} (hA : 0 ≤ A) (lip : ∀ x y, ‖Γ x-Γ y‖ ≤ A*|x-y|)
    (periodic : Function.Periodic Γ 1) (rob : Robust (B.snap (firstTime hab)) δ)
    (small : 2*(A*((b:ℝ)-a)) < δ)
    (bij : ∀ s t (h : s ≤ t), Function.Bijective (B.link s t h).dest) :
    AdmitsStable (Fin (B.count (firstTime hab))) (Fin q) Γ ((b:ℝ)-a) := by
  classical
  let t₀ := firstTime hab
  let t₁ := lastTime hab
  let S := B.snap t₀
  let m := B.count t₀
  let e : Fin m ≃ Tile S := (Fintype.equivFin (Tile S)).symm
  let path (i : Fin m) := B.aligned hab (e i)
  choose left leftLip leftEq using fun i : Fin m =>
    extend_clock (fun t => (path i t).1) (fun s t => (B.aligned_clock_lip hab (e i) bij s t).1)
  choose right rightLip rightEq using fun i : Fin m =>
    extend_clock (fun t => (path i t).2) (fun s t => (B.aligned_clock_lip hab (e i) bij s t).2)
  have gr : LipschitzWith A.toNNReal Γ := LipschitzWith.of_dist_le_mul (fun x y => by
    simpa [dist_eq_norm,Real.norm_eq_abs,Real.coe_toNNReal A hA] using lip x y)
  have lhs (i : Fin m) : left i (a:ℝ) = (path i t₀).1 := leftEq i t₀
  have rhs (i : Fin m) : right i (a:ℝ) = (path i t₀).2 := rightEq i t₀
  have lhe (i : Fin m) : left i (b:ℝ) = (path i t₁).1 := leftEq i t₁
  have rhe (i : Fin m) : right i (b:ℝ) = (path i t₁).2 := rightEq i t₁
  let X : Tiles (Fin m) (a:ℝ) (b:ℝ) := {
    left := left, right := right
    left_cont := fun j => (leftLip j).continuous.continuousOn
    right_cont := fun j => (rightLip j).continuous.continuousOn
    left_anti := fun j => extend_anti hab _ (leftLip j).continuous (fun s t h => by
      rw [leftEq,leftEq]; exact (B.aligned_mono hab (e j) h).1)
    right_mono := fun j => extend_mono hab _ (rightLip j).continuous (fun s t h => by
      rw [rightEq,rightEq]; exact (B.aligned_mono hab (e j) h).2)
    core := fun j => by
      rw [lhs,rhs]
      change (box _).1 - _ < (box _).2 - _
      exact sub_lt_sub_right (positive _) _
    short := fun j => by
      rw [lhe,rhe]
      change span (B.aligned hab (e j) t₁) < 1
      rw [B.aligned_span]
      exact ((B.snap t₁).short _ _ ((B.fromStart hab t₁).dest (e j)).2.property).trans_lt (by norm_num)
    separate := fun i j hne k => by
      rw [lhe,lhe,rhe,rhe]
      let g := B.fromStart hab t₁
      have neq : g.dest (e i) ≠ g.dest (e j) := (bij t₀ t₁ t₁.property.1).1.ne (e.injective.ne hne)
      have disj := sep_int neq (g.shift (e j)-g.shift (e i)-k)
      change (box (g.dest (e i))).2-g.shift (e i) ≤ (box (g.dest (e j))).1-g.shift (e j)+k ∨
        (box (g.dest (e j))).2-g.shift (e j)+k ≤ (box (g.dest (e i))).1-g.shift (e i)
      push_cast at disj
      rcases disj with h | h
      · left; linarith
      · right; linarith }
  let kind (i : Fin m) := (e i).1
  have onto : Function.Surjective kind := by
    intro j
    obtain ⟨I,hI⟩ := rob.1 j
    exact ⟨e.symm ⟨j,I,hI⟩,by simp [kind]⟩
  let delta (i : Fin m) (t : ℝ) := Γ (right i t)-Γ (left i t)
  have dcont (i : Fin m) : Continuous (delta i) :=
    (gr.continuous.comp (rightLip i).continuous).sub (gr.continuous.comp (leftLip i).continuous)
  have idelta (i : Fin m) (t : rationalTimes a b) : delta i (realTime t) = chord Γ (path i t) := by
    simp only [delta,leftEq,rightEq,chord]
  let perm (t : rationalTimes a b) : Fin m ≃ Tile (B.snap t) :=
    e.trans (Equiv.ofBijective (B.fromStart hab t).dest (bij t₀ t t.property.1))
  have sampleChord (t : rationalTimes a b) : ∑ i, delta i (realTime t) = 0 := by
    calc
      _ = ∑ i : Fin m, chord Γ (box (perm t i)) := sum_congr rfl fun i _ =>
        (idelta i t).trans (B.aligned_chord hab periodic (e i) t)
      _ = _ := ((perm t).sum_comp (fun j => chord Γ (box j))).trans (sum_chords _)
  have sampleMass (t : rationalTimes a b) : ∑ i, (right i (realTime t)-left i (realTime t)) = realTime t := by
    calc
      _ = ∑ i : Fin m, span (box (perm t i)) := by
        apply sum_congr rfl
        intro i _
        rw [rightEq,leftEq]
        exact B.aligned_span hab (e i) t
      _ = _ := ((perm t).sum_comp (fun j => span (box j))).trans (sum_spans _)
  refine ⟨a,b,le_rfl,X,kind,onto,?_,?_,?_⟩
  · intro t ht i j same
    apply extend_closed hab (P := fun z => delta i z = delta j z) (isClosed_eq (dcont i) (dcont j)) _ t ht
    intro r
    rw [idelta,idelta]
    exact B.aligned_fixed_class hab hA lip periodic rob small bij r (e i) (e j) same
  · apply extend_closed hab (P := fun t => ∑ i, delta i t = 0)
      (isClosed_eq (continuous_finsetSum _ (fun i _ => dcont i)) continuous_const) sampleChord
  · apply extend_closed hab (P := fun t => ∑ i, (right i t-left i t) = t)
      (isClosed_eq (continuous_finsetSum _ (fun i _ => (rightLip i).continuous.sub (leftLip i).continuous))
        continuous_id) sampleMass

def outerTime (u v : rationalTimes a b) (s : rationalTimes u.val v.val) : rationalTimes a b :=
  ⟨s.val,u.property.1.trans s.property.1,s.property.2.trans v.property.2⟩

def subBand (u v : rationalTimes a b) : Band q Γ u.val v.val where
  snap t := B.snap (outerTime u v t)
  nested s t h := B.nested (outerTime u v s) (outerTime u v t) h

/-- The constant-cardinality interval is made of genuine stable circle
tiles, with a positive width fixed from the original band and lower chord
bound alone. The grid index and tile multiplicities are absent from the
choice of the initial rational band. -/
theorem robust_admits (hab' : a < b) {A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ)
    (lip : ∀ x y, ‖Γ x-Γ y‖ ≤ A*|x-y|) (periodic : Function.Periodic Γ 1)
    (rob : ∀ t, Robust (B.snap t) δ) (small : 2*(A*((b:ℝ)-a)) < δ) :
    let K := ⌈A*(b:ℝ)/δ⌉₊
    ∃ m ≤ K, AdmitsStable (Fin m) (Fin q) Γ (((b:ℝ)-a)/((K:ℝ)+1)) := by
  let K := ⌈A*(b:ℝ)/δ⌉₊
  have ab : (a:ℝ) < b := by exact_mod_cast hab'
  have pos : 0 ≤ A*((b:ℝ)-a) := mul_nonneg hA (sub_nonneg.mpr ab.le)
  have weak : A*((b:ℝ)-a) < δ := by linarith
  have ant := B.count_antitone hA rob lip weak
  obtain ⟨u,v,huv,width,constant⟩ := constant_count_window hab' K B.count ant
    (B.count_upper hA hδ rob lip)
  let D := B.subBand u v
  have uv : u.val ≤ v.val := huv.le
  let t₀ := firstTime uv
  have within (t : rationalTimes u.val v.val) : u ≤ outerTime u v t ∧ outerTime u v t ≤ v := t.property
  have chartRob (t : rationalTimes u.val v.val) : Robust (D.snap t) δ := rob _
  have count (t : rationalTimes u.val v.val) : D.count t = B.count u :=
    constant _ (within t).1 (within t).2
  have subSmall : 2*(A*(realTime v-realTime u)) < δ := by
    have hu : (a:ℝ) ≤ realTime u := by exact_mod_cast u.property.1
    have hv : realTime v ≤ b := by exact_mod_cast v.property.2
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hA) (by norm_num : (0:ℝ) ≤ 2)).trans_lt small
  have bij (s t : rationalTimes u.val v.val) (hst : s ≤ t) : Function.Bijective (D.link s t hst).dest := by
    apply (Fintype.bijective_iff_surjective_and_card _).mpr
    refine ⟨?_,(count s).trans (count t).symm⟩
    apply robust_no_birth _ (chartRob t) hA lip
    have hs : (a:ℝ) ≤ realTime s := by exact_mod_cast u.property.1.trans s.property.1
    have ht : realTime t ≤ b := by exact_mod_cast t.property.2.trans v.property.2
    exact (mul_le_mul_of_nonneg_left (by linarith : realTime t-realTime s ≤ b-a) hA).trans_lt weak
  have result := D.stable_of_bijective uv hA lip periodic (chartRob t₀) subSmall bij
  have width' : realTime v-realTime u = ((b:ℝ)-a)/((K:ℝ)+1) := by exact_mod_cast width
  refine ⟨D.count t₀,(count t₀).le.trans (B.count_upper hA hδ rob lip u),?_⟩
  rwa [← width']

end Band

#print axioms Band.robust_admits

open Marsh.GeometricInduction (Observation time)

theorem robust_of_not_deficient {q Γ t} (C : Snap q Γ t) {δ : ℝ}
    (h : ¬ DeficientAt C δ) : Robust C δ := by
  refine ⟨?_,?_,?_⟩
  · intro i
    by_contra missing
    exact h (Or.inl ⟨i,missing⟩)
  · exact fun i => (lt_of_not_ge fun low => h (Or.inr (Or.inl ⟨i,low⟩))).le
  · exact fun i j ne => (lt_of_not_ge fun close => h (Or.inr (Or.inr ⟨i,j,ne,close⟩))).le

/-- A curve specified on the doubled lift can be replaced by its global
periodic extension, since all snapshot endpoints lie in [0,2]. -/
def changeCurve {q Γ g t} (C : Snap q Γ t) (agree : Set.EqOn Γ g (Set.Icc 0 2)) : Snap q g t := by
  have same (i : Fin q) (I : Endpoints) (hi : I ∈ (C.row i).tiles) : chord g I = chord Γ I := by
    have bound := (C.row i).within I hi
    have pos := ((C.row i).positive I hi).le
    simp only [chord,← agree ⟨bound.1.trans pos,bound.2⟩,← agree ⟨bound.1,pos.trans bound.2⟩]
  exact {
    row := C.row, value := C.value, start := C.start, short := C.short, mass := C.mass, disjoint := C.disjoint
    common := fun i I hi => (same i I hi).trans (C.common i I hi)
    neutral := (sum_congr rfl fun i _ => sum_congr rfl (same i)).trans C.neutral }

private theorem tiny_right_band {T : ℝ} (s : Observation T) {ε A : ℝ} (hε : 0 < ε) (hA : 0 ≤ A) :
    ∃ b : ℚ, s.val < b ∧ (b:ℝ) < T ∧ (b:ℝ)-time s < ε ∧ 2*(A*((b:ℝ)-time s)) < ε := by
  let R := min T (time s + min ε (ε/(2*(A+1))))
  have pos : time s < R := lt_min s.property.2
    (lt_add_of_pos_right _ (lt_min hε (div_pos hε (by positivity))))
  obtain ⟨b,hb,bound⟩ := exists_rat_btwn pos
  have upper := bound.trans_le (min_le_right T (time s + min ε (ε/(2*(A+1)))))
  have diff : (b:ℝ)-time s < min ε (ε/(2*(A+1))) := by linarith
  have small := (lt_div_iff₀ (by positivity : 0 < 2*(A+1))).mp (diff.trans_le (min_le_right ..))
  exact ⟨b,by change (s.val : ℝ) < (b:ℝ) at hb; exact_mod_cast hb,bound.trans_le (min_le_left ..),diff.trans_le (min_le_left ..),
    by nlinarith only [small,hb]⟩

/-- Dense deficiency in the exact form used by `dyadic_drop_of_dense_deficiency`.

The snapshot curve `raw` may be defined only with the correct values on the
doubled lift. Its periodic plane representative is compared through an
additive map to the normed space in which the radial direction has norm one.
No identification of the maximum norm on coordinate pairs with the
Euclidean norm is used. -/
theorem dense_deficiency {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : ℝ} (q : ℕ) (grid : ℕ → ℕ) (diverges : Filter.Tendsto grid Filter.atTop Filter.atTop)
    (raw plane : ℕ → ℝ → Endpoints) (F : Endpoints →+ V)
    (agree : ∀ n, Set.EqOn (raw n) (plane n) (Set.Icc 0 2))
    (period : ∀ n, Function.Periodic (plane n) 1) (A : ℝ) (hA : 0 ≤ A)
    (planeLip : ∀ n x y, ‖plane n x-plane n y‖ ≤ A*|x-y|)
    (B e : ℝ → V) (bLip C L : ℝ) (closed : B 0 = B 1) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (slope : ((2:ℝ)^(2*q)-1)*bLip < L) (unit : ∀ s, ‖e s‖ = 1)
    (baseLip : ∀ s t, ‖B s-B t‖ ≤ bLip*|s-t|) (dirLip : ∀ s t, ‖e s-e t‖ ≤ C*|s-t|)
    (representation : ∀ n, F ∘ plane n = TileSweepWindow.periodicCurve (grid n+1) L B e)
    (snap : ∀ n (t : Observation T), Configuration q GeometricInduction.shifts (raw n) (time t))
    (nested : ∀ n s t, time s < time t → Nested (snap n s) (snap n t)) :
    ∀ (t : Observation T) ε, 0 < ε → ∀ᶠ n in Filter.atTop,
      ∃ s, |time s-time t| ≤ ε ∧ DeficientAt (snap n s) ε := by
  classical
  intro t ε hε
  obtain ⟨b,ab,bT,near,small⟩ := tiny_right_band t hε hA
  let obs (s : rationalTimes t.val b) : Observation T := ⟨s.val, by
    have lo : time t ≤ realTime s := by change (t.val : ℝ) ≤ (s.val : ℝ); exact_mod_cast s.property.1
    have hi : realTime s ≤ (b:ℝ) := by exact_mod_cast s.property.2
    exact ⟨t.property.1.trans_le lo,hi.trans_lt bT⟩⟩
  let K := ⌈A*(b:ℝ)/ε⌉₊
  let δ := ((b:ℝ)-time t)/((K:ℝ)+1)
  have hδ : 0 < δ := div_pos (sub_pos.mpr (by change (t.val : ℝ) < (b : ℝ); exact_mod_cast ab)) (by positivity)
  let bad := {k : ℕ | 0 < k ∧ ∃ m ≤ K, TileSweepWindow.AdmitsStable (Fin m) (Fin q)
    (TileSweepWindow.periodicCurve k L B e) δ}
  have finite : bad.Finite := TileSweepWindow.finite_stable_meshes_bounded_tiles K q B e δ bLip C L
    hδ closed hC hL slope unit baseLip dirLip
  have good : ∀ᶠ k in Filter.atTop, k ∉ bad := by
    rw [← Nat.cofinite_eq_atTop]
    exact finite.eventually_cofinite_notMem
  have eventuallyGood := ((Filter.tendsto_add_atTop_nat 1).comp diverges).eventually good
  filter_upwards [eventuallyGood] with n excludes
  by_contra no
  have rob (s : rationalTimes t.val b) : Robust (snap n (obs s)) ε := by
    apply robust_of_not_deficient
    intro deficient
    apply no
    refine ⟨obs s,?_,deficient⟩
    have h₀ : time t ≤ realTime s := by change (t.val : ℝ) ≤ (s.val : ℝ); exact_mod_cast s.property.1
    have h₁ : realTime s ≤ (b:ℝ) := by exact_mod_cast s.property.2
    change |realTime s-time t| ≤ ε
    rw [abs_of_nonneg (sub_nonneg.mpr h₀)]
    linarith
  let band : Band q (plane n) t.val b := {
    snap := fun s => changeCurve (snap n (obs s)) (agree n)
    nested := fun s r h => nested n (obs s) (obs r) (by change (s.val : ℝ) < (r.val : ℝ); exact_mod_cast h) }
  have bandRob (s : rationalTimes t.val b) : Robust (band.snap s) ε := rob s
  obtain ⟨m,hm,stable⟩ := band.robust_admits ab hA hε (planeLip n) (period n) bandRob small
  have mapped := stable.map F
  rw [representation n] at mapped
  exact excludes ⟨Nat.succ_pos _,m,hm,mapped⟩

#print axioms dense_deficiency

end Marsh.RobustWindow

import Marsh.WeightedClock
import Marsh.EndpointWindows

/-!
# From growing circle tiles to ordered weighted clocks

A tile has continuous outward-monotone lifted ends and final length less
than one. Its open final interval is disjoint from every integral translate
of the open final interval of every other tile. The two wings swept by its
ends are separated by its positive initial core.
-/

namespace Marsh.TileSweepWindow

open Finset
open Marsh.WeightedClock.Dyadic

/-- Disjoint circular interiors, represented by their fractional-part images,
give the separation inequality for every relative lift. -/
theorem projected_interiors_order {l r c d : ℝ} (hl : l < r) (hc : c < d)
    (separate : Disjoint (Int.fract '' Set.Ioo l r) (Int.fract '' Set.Ioo c d)) (k : ℤ) :
    r ≤ c+k ∨ d+k ≤ l := by
  by_contra! overlap
  have common : max l (c+k) < min r (d+k) := max_lt (lt_min hl overlap.2)
    (lt_min overlap.1 (by linarith))
  obtain ⟨z,h₁,h₂⟩ := exists_between common
  have first : z ∈ Set.Ioo l r := ⟨(le_max_left ..).trans_lt h₁, h₂.trans_le (min_le_left ..)⟩
  have second : z-(k:ℝ) ∈ Set.Ioo c d :=
    ⟨by linarith [(le_max_right l (c+k)).trans_lt h₁],
      by linarith [h₂.trans_le (min_le_right r (d+k))]⟩
  exact Set.disjoint_left.mp separate ⟨z,first,rfl⟩ ⟨z-k,second,by simp⟩

structure Tiles (T : Type*) (a b : ℝ) where
  left : T → ℝ → ℝ
  right : T → ℝ → ℝ
  left_cont : ∀ j, ContinuousOn (left j) (Set.Icc a b)
  right_cont : ∀ j, ContinuousOn (right j) (Set.Icc a b)
  left_anti : ∀ j, AntitoneOn (left j) (Set.Icc a b)
  right_mono : ∀ j, MonotoneOn (right j) (Set.Icc a b)
  core : ∀ j, left j a < right j a
  short : ∀ j, right j b - left j b < 1
  separate : ∀ i j, i ≠ j → ∀ k : ℤ,
    right i b ≤ left j b + k ∨ right j b + k ≤ left i b

namespace Tiles

variable {T : Type*} {a b : ℝ} (A : Tiles T a b)

/-- False denotes the starting endpoint, true the finishing endpoint. -/
def endpoint (j : T × Bool) := if j.2 then A.right j.1 else A.left j.1
def wingLow (j : T × Bool) := if j.2 then A.right j.1 a else A.left j.1 b
def wingHigh (j : T × Bool) := if j.2 then A.right j.1 b else A.left j.1 a

theorem endpoint_cont (j : T × Bool) : ContinuousOn (A.endpoint j) (Set.Icc a b) := by
  obtain ⟨k,d⟩ := j
  cases d
  · exact A.left_cont k
  · exact A.right_cont k

theorem endpoint_mono (j : T × Bool) :
    MonotoneOn (A.endpoint j) (Set.Icc a b) ∨ AntitoneOn (A.endpoint j) (Set.Icc a b) := by
  obtain ⟨k,d⟩ := j
  cases d
  · exact Or.inr (A.left_anti k)
  · exact Or.inl (A.right_mono k)

theorem in_wing (j : T × Bool) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    A.wingLow j ≤ A.endpoint j t ∧ A.endpoint j t ≤ A.wingHigh j := by
  obtain ⟨k,d⟩ := j
  have hab := ht.1.trans ht.2
  cases d
  · exact ⟨A.left_anti k ht ⟨hab, le_rfl⟩ ht.2, A.left_anti k ⟨le_rfl, hab⟩ ht ht.1⟩
  · exact ⟨A.right_mono k ⟨le_rfl, hab⟩ ht ht.1, A.right_mono k ht ⟨hab, le_rfl⟩ ht.2⟩

theorem wing_in_tile (hab : a ≤ b) (j : T × Bool) :
    A.left j.1 b ≤ A.wingLow j ∧ A.wingHigh j ≤ A.right j.1 b := by
  obtain ⟨k,d⟩ := j
  have hl := A.left_anti k ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  have hr := A.right_mono k ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  cases d
  · exact ⟨le_rfl, (A.core k).le.trans hr⟩
  · exact ⟨hl.trans (A.core k).le, le_rfl⟩

theorem endpoint_short (hab : a ≤ b) (j : T × Bool) : |A.endpoint j b-A.endpoint j a| < 1 := by
  have h := A.wing_in_tile hab j
  have h₀ := A.in_wing j (t := a) ⟨le_rfl, hab⟩
  have h₁ := A.in_wing j (t := b) ⟨hab, le_rfl⟩
  exact abs_lt.mpr ⟨by linarith [A.short j.1, h.1, h.2, h₀.2, h₁.1],
    by linarith [A.short j.1, h.1, h.2, h₀.1, h₁.2]⟩

/-- Any two distinct labeled wings admit a weak spatial order *after any*
integral shifts of the two lifts. This includes stationary ends and contacts.
For ends of the same tile its initial core and its proper final length
supply the two possible cyclic separations. -/
theorem shifted_wings_compare (hab : a ≤ b) {i j : T × Bool} (hne : i ≠ j) (m l : ℤ) :
    A.wingHigh i - m ≤ A.wingLow j - l ∨ A.wingHigh j - l ≤ A.wingLow i - m := by
  have hi := A.wing_in_tile hab i
  have hj := A.wing_in_tile hab j
  by_cases tile : i.1 = j.1
  · have hshort := A.short i.1
    rw [← tile] at hj
    rcases lt_trichotomy m l with h | h | h
    · right
      have h' : (m:ℝ)+1 ≤ l := by exact_mod_cast (show m+1 ≤ l by omega)
      linarith [hi.1, hj.2]
    · subst l
      obtain ⟨u,d⟩ := i
      obtain ⟨v,s⟩ := j
      change u = v at tile
      subst v
      cases d <;> cases s <;> simp_all [wingLow, wingHigh, (A.core u).le]
    · left
      have h' : (l:ℝ)+1 ≤ m := by exact_mod_cast (show l+1 ≤ m by omega)
      linarith [hi.2, hj.1]
  · rcases A.separate i.1 j.1 tile (m-l) with h | h
    · left; push_cast at h; linarith [hi.2, hj.1]
    · right; push_cast at h; linarith [hi.1, hj.2]

end Tiles


/-- Sorting by the sum of lower and upper endpoints resolves weakly ordered
intervals, even when several stationary intervals have the same value. -/
theorem enumerate_wings {S : Type*} [Fintype S] (l r : S → ℝ)
    (compare : ∀ i j, i ≠ j → r i ≤ l j ∨ r j ≤ l i) :
    ∃ σ : Fin (Fintype.card S) ≃ S, ∀ i j, i < j → r (σ i) ≤ l (σ j) := by
  classical
  let base := (Fintype.equivFin S).symm
  let key (i : Fin (Fintype.card S)) := l (base i) + r (base i)
  let σ := (Tuple.sort key).trans base
  refine ⟨σ, ?_⟩
  intro i j hij
  have order : l (σ i) + r (σ i) ≤ l (σ j) + r (σ j) := Tuple.monotone_sort key hij.le
  rcases compare (σ i) (σ j) (fun h => hij.ne (σ.injective h)) with h | h
  · exact h
  · linarith

private def extendFin {p : ℕ} {V : Type*} [Zero V] (f : Fin p → V) (j : ℕ) : V :=
  if h : j < p then f ⟨j,h⟩ else 0

private theorem sum_enumerated {S V : Type*} [Fintype S] [AddCommMonoid V]
    (σ : Fin (Fintype.card S) ≃ S) (F : S → V) (G : ℕ → V)
    (eqv : ∀ i : Fin (Fintype.card S), G i = F (σ i)) :
    ∑ j ∈ range (Fintype.card S), G j = ∑ i, F i := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact (sum_congr rfl fun j _ => eqv j).trans (σ.sum_comp F)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Apply the finite dyadic bound to an arbitrary finite endpoint label
set. Only pairwise comparability of the swept ranges is required. -/
theorem unsorted_window_bound {S : Type*} [Fintype S] {n : ℕ} (hn : 0 < n)
    {u v : ℝ} (huv : u ≤ v) (x : S → ℝ → ℝ) (w l r : S → ℝ)
    (continuous : ∀ i, ContinuousOn (x i) (Set.Icc u v))
    (mono : ∀ i, MonotoneOn (x i) (Set.Icc u v) ∨ AntitoneOn (x i) (Set.Icc u v))
    (chart : ∀ i t, t ∈ Set.Icc u v → x i t ∈ Set.Icc (0:ℝ) 1)
    (wing : ∀ i t, t ∈ Set.Icc u v → l i ≤ x i t ∧ x i t ≤ r i)
    (compare : ∀ i j, i ≠ j → r i ≤ l j ∨ r j ≤ l i)
    (B e : ℝ → E) (bLip C L : ℝ) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (gap : ((2:ℝ)^Fintype.card S-1)*bLip < L) (unit : ∀ s, ‖e s‖ = 1)
    (baseLip : ∀ s t, ‖B s - B t‖ ≤ bLip*|s-t|)
    (dirLip : ∀ s t, ‖e s - e t‖ ≤ C*|s-t|)
    (neutral : ∀ t ∈ Set.Icc u v, ∑ i, w i • (B (x i t) + radialWave n L e (x i t)) = 0) :
    (∑ i, |w i| * |x i v - x i u|) ≤
      (((2:ℝ)^Fintype.card S-1)*((L*(4+C/2)/n)*(∑ i, |w i|))) /
        (L-((2:ℝ)^Fintype.card S-1)*bLip) := by
  classical
  obtain ⟨σ, sorted⟩ := enumerate_wings l r compare
  let pos := extendFin (fun i => x (σ i))
  let weights := extendFin (fun i => w (σ i))
  have atPos (i : ℕ) (hi : i < Fintype.card S) : pos i = x (σ ⟨i,hi⟩) := by simp [pos,extendFin,hi]
  have atWeight (i : ℕ) (hi : i < Fintype.card S) : weights i = w (σ ⟨i,hi⟩) := by simp [weights,extendFin,hi]
  let X : OrderedClocks (Fintype.card S) u v := {
    position := pos
    cont := fun i hi => atPos i hi ▸ continuous _
    mono := fun i hi => atPos i hi ▸ mono _
    bounded := fun i hi => atPos i hi ▸ chart _
    sweep_le := by
      intro i j hij hj s hs t ht
      rw [atPos i (hij.trans hj), atPos j hj]
      exact (wing _ _ hs).2.trans ((sorted _ _ hij).trans (wing _ _ ht).1) }
  have balanced (t : ℝ) (ht : t ∈ Set.Icc u v) :
      ∑ j ∈ range (Fintype.card S), weights j • (B (X.position j t)+radialWave n L e (X.position j t)) = 0 := by
    apply Eq.trans _ (neutral t ht)
    apply sum_enumerated σ
    exact fun i => by simp [X, atPos _ i.isLt, atWeight _ i.isLt]
  have evalTravel : (∑ j ∈ range (Fintype.card S), travel X weights j) =
      ∑ i, |w i| * |x i v - x i u| := by
    apply sum_enumerated σ
    exact fun i => by simp [X, travel, atPos _ i.isLt, atWeight _ i.isLt]
  have evalWeights : (∑ j ∈ range (Fintype.card S), |weights j|) = ∑ i, |w i| := by
    apply sum_enumerated σ
    exact fun i => by rw [atWeight _ i.isLt]
  rw [← evalTravel, ← evalWeights]
  exact ordered_window_bound hn huv X weights B e bLip C L hC hL gap unit baseLip dirLip balanced

section Representatives

variable {T A : Type*} [Fintype T] [Fintype A] [DecidableEq A]

def multiplicity (kind : T → A) (j : A) : ℕ := (univ.filter (fun i => kind i = j)).card

theorem sum_multiplicity (kind : T → A) :
    (∑ j, (multiplicity kind j : ℝ)) = Fintype.card T := by
  simpa [multiplicity] using sum_fiberwise univ kind (fun _ => (1:ℝ))

/-- Representatives may be chosen *after* the window, allowing their
weighted travel to dominate the sum over all actual tiles. -/
theorem maximal_representatives (kind : T → A) (onto : Function.Surjective kind)
    (d : T → ℝ) :
    ∃ rep : A → T, (∀ j, kind (rep j) = j) ∧
      (∑ i, d i) ≤ ∑ j, (multiplicity kind j:ℝ)*d (rep j) := by
  classical
  have chooseOne (j : A) : ∃ i, kind i = j ∧ ∀ k, kind k = j → d k ≤ d i := by
    obtain ⟨i, hi⟩ := onto j
    let F := univ.filter fun k => kind k = j
    have nonempty : F.Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    obtain ⟨k,hk,top⟩ := exists_max_image F d nonempty
    exact ⟨k,(mem_filter.mp hk).2, fun t ht => top t (mem_filter.mpr ⟨mem_univ _,ht⟩)⟩
  choose rep hrep maximal using chooseOne
  refine ⟨rep,hrep,?_⟩
  rw [← sum_fiberwise univ kind d]
  apply sum_le_sum
  intro j _
  apply (sum_le_sum (fun k hk => maximal j k (mem_filter.mp hk).2)).trans_eq
  simp [multiplicity]

theorem regroup_chords (kind : T → A) (rep : A → T) (hrep : ∀ j, kind (rep j) = j)
    (v : T → E) (same : ∀ i j, kind i = kind j → v i = v j) :
    (∑ j, (multiplicity kind j:ℝ) • v (rep j)) = ∑ i, v i := by
  rw [← sum_fiberwise univ kind v]
  apply sum_congr rfl
  intro j _
  calc
    _ = ∑ _i ∈ univ.filter (fun i => kind i = j), v (rep j) := by
      simp [multiplicity, Nat.cast_smul_eq_nsmul]
    _ = _ := sum_congr rfl fun i hi => same _ _ ((hrep j).trans (mem_filter.mp hi).2.symm)

end Representatives

namespace Tiles

variable {T Q : Type*} [Fintype T] [Fintype Q] [DecidableEq Q]
variable {a b u v : ℝ}

/-- Total outward travel of the two ends of one tile on a subwindow. -/
def motion (X : Tiles T a b) (u v : ℝ) (j : T) : ℝ :=
  (X.right j v-X.right j u) + (X.left j u-X.left j v)

theorem motion_sum (X : Tiles T a b) (mass : ∀ t ∈ Set.Icc a b,
    ∑ j, (X.right j t-X.left j t) = t) (hu : u ∈ Set.Icc a b) (hv : v ∈ Set.Icc a b) :
    (∑ j, X.motion u v j) = v-u := by
  calc
    _ = ∑ j, ((X.right j v-X.left j v) - (X.right j u-X.left j u)) :=
      sum_congr rfl fun j _ => by unfold motion; ring
    _ = _ := by rw [sum_sub_distrib,mass v hv,mass u hu]

/-- One seam-free window, with the selected representative tile of each
chord type. The chart choices are needed only for the representative ends. -/
theorem charted_representatives_bound {n : ℕ} (hn : 0 < n) (X : Tiles T a b)
    (hu : a ≤ u) (huv : u ≤ v) (hv : v ≤ b) (kind : T → Q) (rep : Q → T)
    (rep_kind : ∀ j, kind (rep j) = j) (shift : Q × Bool → ℤ)
    (chart : ∀ j : Q × Bool, ∀ t ∈ Set.Icc u v,
      X.endpoint (rep j.1,j.2) t-shift j ∈ Set.Icc (0:ℝ) 1)
    (B e Γ : ℝ → E) (periodic : Function.Periodic Γ 1) (bLip C L : ℝ)
    (onChart : ∀ s ∈ Set.Icc (0:ℝ) 1, Γ s = B s + radialWave n L e s)
    (hC : 0 ≤ C) (hL : 0 ≤ L) (gap : ((2:ℝ)^(2*Fintype.card Q)-1)*bLip < L)
    (unit : ∀ s, ‖e s‖ = 1) (baseLip : ∀ s t, ‖B s - B t‖ ≤ bLip*|s-t|)
    (dirLip : ∀ s t, ‖e s - e t‖ ≤ C*|s-t|)
    (same : ∀ t ∈ Set.Icc a b, ∀ i j, kind i = kind j →
      Γ (X.right i t) - Γ (X.left i t) = Γ (X.right j t) - Γ (X.left j t))
    (neutral : ∀ t ∈ Set.Icc a b, ∑ i, (Γ (X.right i t) - Γ (X.left i t)) = 0) :
    (∑ j, (multiplicity kind j:ℝ) * X.motion u v (rep j)) ≤
      (((2:ℝ)^(2*Fintype.card Q)-1) * ((L*(4+C/2)/n)*(2*(Fintype.card T:ℝ)))) /
        (L-((2:ℝ)^(2*Fintype.card Q)-1)*bLip) := by
  classical
  let pick (j : Q × Bool) : T × Bool := (rep j.1,j.2)
  let y (j : Q × Bool) (t : ℝ) := X.endpoint (pick j) t - shift j
  let w (j : Q × Bool) : ℝ := if j.2 then (multiplicity kind j.1:ℝ) else -(multiplicity kind j.1:ℝ)
  let l (j : Q × Bool) := X.wingLow (pick j)-shift j
  let r (j : Q × Bool) := X.wingHigh (pick j)-shift j
  have sub : Set.Icc u v ⊆ Set.Icc a b := Set.Icc_subset_Icc hu hv
  have wa : u ∈ Set.Icc a b := sub ⟨le_rfl,huv⟩
  have wb : v ∈ Set.Icc a b := sub ⟨huv,le_rfl⟩
  have inj : Function.Injective pick := by
    intro i j h
    apply Prod.ext
    · have hh : rep i.1 = rep j.1 := congrArg Prod.fst h
      simpa only [rep_kind] using congrArg kind hh
    · exact congrArg (fun z : T × Bool => z.2) h
  have continuous (j : Q × Bool) : ContinuousOn (y j) (Set.Icc u v) :=
    ((X.endpoint_cont _).mono sub).sub continuousOn_const
  have mono (j : Q × Bool) : MonotoneOn (y j) (Set.Icc u v) ∨ AntitoneOn (y j) (Set.Icc u v) := by
    rcases X.endpoint_mono (pick j) with h | h
    · exact Or.inl fun _ hs _ ht hst => sub_le_sub_right (h (sub hs) (sub ht) hst) _
    · exact Or.inr fun _ hs _ ht hst => sub_le_sub_right (h (sub hs) (sub ht) hst) _
  have wing (j : Q × Bool) (t : ℝ) (ht : t ∈ Set.Icc u v) : l j ≤ y j t ∧ y j t ≤ r j := by
    have h := X.in_wing (pick j) (sub ht)
    exact ⟨sub_le_sub_right h.1 _,sub_le_sub_right h.2 _⟩
  have compare (i j : Q × Bool) (hij : i ≠ j) : r i ≤ l j ∨ r j ≤ l i :=
    X.shifted_wings_compare (hu.trans (huv.trans hv)) (fun he => hij (inj he)) _ _
  have balance (t : ℝ) (ht : t ∈ Set.Icc u v) :
      ∑ j, w j • (B (y j t)+radialWave n L e (y j t)) = 0 := by
    have rewriteValue (j : Q × Bool) : B (y j t)+radialWave n L e (y j t) = Γ (X.endpoint (pick j) t) := by
      rw [← onChart _ (chart _ _ ht)]
      simpa [y] using (periodic.sub_int_mul_eq (x := X.endpoint (pick j) t) (shift j))
    simp only [rewriteValue]
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ j, (multiplicity kind j:ℝ) • (Γ (X.right (rep j) t) - Γ (X.left (rep j) t)) := by
        apply sum_congr rfl
        intro j _
        simp [w, pick, endpoint, sub_eq_add_neg, add_comm]
      _ = _ := (regroup_chords kind rep rep_kind _ (same t (sub ht))).trans (neutral t (sub ht))
  have weightSum : (∑ j, |w j|) = 2*(Fintype.card T:ℝ) := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool,w, ↓reduceIte, Bool.false_eq_true, abs_neg, Nat.abs_cast,
      ← two_mul, ← mul_sum, sum_multiplicity]
  have travelSum : (∑ j, |w j| * |y j v-y j u|) =
      ∑ j, (multiplicity kind j:ℝ) * X.motion u v (rep j) := by
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro j _
    have hr := X.right_mono (rep j) wa wb huv
    have hl := X.left_anti (rep j) wa wb huv
    simp [w, y, pick, endpoint, motion, abs_of_nonneg (sub_nonneg.mpr hr),
      abs_of_nonpos (sub_nonpos.mpr hl)]
    ring
  have num : Fintype.card (Q × Bool) = 2*Fintype.card Q := by simp [Nat.mul_comm]
  have h := unsorted_window_bound hn huv y w l r continuous mono chart wing compare B e bLip C L
    hC hL (by simpa [num] using gap) unit baseLip dirLip balance
  rwa [travelSum,weightSum,num] at h

/-- Local geometric obstruction for an actual stable family of growing
circle tiles. The type count determines the slope threshold. The total
number of actual tiles enters only in the finite-grid error and in the
choice of a common seam-free time window. -/
theorem stable_window_bound {n : ℕ} (hn : 0 < n) (hab : a < b) (X : Tiles T a b)
    (kind : T → Q) (onto : Function.Surjective kind) (B e Γ : ℝ → E)
    (periodic : Function.Periodic Γ 1) (bLip C L : ℝ)
    (onChart : ∀ s ∈ Set.Icc (0:ℝ) 1, Γ s = B s + radialWave n L e s)
    (hC : 0 ≤ C) (hL : 0 ≤ L) (gap : ((2:ℝ)^(2*Fintype.card Q)-1)*bLip < L)
    (unit : ∀ s, ‖e s‖ = 1) (baseLip : ∀ s t, ‖B s - B t‖ ≤ bLip*|s-t|)
    (dirLip : ∀ s t, ‖e s - e t‖ ≤ C*|s-t|)
    (same : ∀ t ∈ Set.Icc a b, ∀ i j, kind i = kind j →
      Γ (X.right i t) - Γ (X.left i t) = Γ (X.right j t) - Γ (X.left j t))
    (neutral : ∀ t ∈ Set.Icc a b, ∑ i, (Γ (X.right i t) - Γ (X.left i t)) = 0)
    (mass : ∀ t ∈ Set.Icc a b, ∑ i, (X.right i t-X.left i t) = t) :
    (b-a)/(2*(Fintype.card T:ℝ)+1) ≤
      (((2:ℝ)^(2*Fintype.card Q)-1) * ((L*(4+C/2)/n)*(2*(Fintype.card T:ℝ)))) /
        (L-((2:ℝ)^(2*Fintype.card Q)-1)*bLip) := by
  classical
  obtain ⟨u,v,hu,hv,width,charts⟩ := EndpointWindows.common_seam_free_window hab X.endpoint
    X.endpoint_cont X.endpoint_mono (X.endpoint_short hab.le)
  have width' : (b-a)/(2*(Fintype.card T:ℝ)+1) ≤ v-u := by simpa [mul_comm] using width
  have huv : u ≤ v := by
    have pos : 0 < (b-a)/(2*(Fintype.card T:ℝ)+1) := div_pos (sub_pos.mpr hab) (by positivity)
    linarith
  choose k hk using charts
  obtain ⟨rep,hrep,dominates⟩ := maximal_representatives kind onto (X.motion u v)
  rw [X.motion_sum mass ⟨hu,huv.trans hv⟩ ⟨hu.trans huv,hv⟩] at dominates
  exact (width'.trans dominates).trans (charted_representatives_bound hn X hu huv hv kind rep hrep
    (fun j => k (rep j.1,j.2)) (fun j => hk (rep j.1,j.2)) B e Γ periodic bLip C L onChart
    hC hL gap unit baseLip dirLip same neutral)

end Tiles

/-- The full perturbed curve periodically continued from the fixed unit
mesh chart. It agrees at the two seam representatives whenever the base
has the same endpoint values because the mesh height vanishes there. -/
noncomputable def periodicCurve (n : ℕ) (L : ℝ) (B e : ℝ → E) (t : ℝ) : E :=
  B (Int.fract t) + radialWave n L e (Int.fract t)

theorem periodicCurve_periodic (n : ℕ) (L : ℝ) (B e : ℝ → E) :
    Function.Periodic (periodicCurve n L B e) 1 := by
  intro s
  simp only [periodicCurve,Int.fract_add_one]

theorem periodicCurve_chart {n : ℕ} (hn : 0 < n) (L : ℝ) (B e : ℝ → E)
    (closed : B 0 = B 1) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    periodicCurve n L B e s = B s + radialWave n L e s := by
  rcases lt_or_eq_of_le hs.2 with h | rfl
  · simp only [periodicCurve,Int.fract_eq_self.mpr ⟨hs.1,h⟩]
  · have h₀ : height n 0 = 0 := Metric.infDist_zero_of_mem (by
      simpa using (blockStart_mem (n := n) (Nat.zero_le n)))
    have h₁ : height n 1 = 0 := Metric.infDist_zero_of_mem (by
      simpa [blockStart_self hn] using (blockStart_mem (n := n) (le_rfl : n ≤ n)))
    simp [periodicCurve,radialWave,h₀,h₁,closed]

/-- Existence of a positive-width stable tile window for a curve. The actual
tile type and the type of chord classes are separate parameters. -/
def AdmitsStable (T Q : Type*) [Fintype T] (Γ : ℝ → E) (δ : ℝ) : Prop :=
  ∃ a b : ℝ, δ ≤ b-a ∧ ∃ (X : Tiles T a b) (kind : T → Q), Function.Surjective kind ∧
    (∀ t ∈ Set.Icc a b, ∀ i j, kind i = kind j →
      Γ (X.right i t) - Γ (X.left i t) = Γ (X.right j t) - Γ (X.left j t)) ∧
    (∀ t ∈ Set.Icc a b, ∑ i, (Γ (X.right i t) - Γ (X.left i t)) = 0) ∧
    ∀ t ∈ Set.Icc a b, ∑ i, (X.right i t-X.left i t) = t

omit [NormedSpace ℝ E] in
theorem AdmitsStable.map {T Q : Type*} [Fintype T] {Γ : ℝ → E} {δ : ℝ}
    {V : Type*} [NormedAddCommGroup V] (F : E →+ V) (h : AdmitsStable T Q Γ δ) :
    AdmitsStable T Q (F ∘ Γ) δ := by
  obtain ⟨a,b,wide,X,kind,onto,same,zero,mass⟩ := h
  refine ⟨a,b,wide,X,kind,onto,?_,?_,mass⟩
  · intro t ht i j eqv
    simpa only [Function.comp_apply,← F.map_sub] using congrArg F (same t ht i j eqv)
  · intro t ht
    simpa only [Function.comp_apply,map_sum,map_sub,map_zero] using congrArg F (zero t ht)

/-- For a positive lower bound on the stable-window width, only finitely
many members of the actual dyadic perturbation sequence admit such a
family. Times, interval lifts, representatives, and the class assignment
can all depend on the grid. -/
theorem finite_stable_meshes (T Q : Type*) [Fintype T] [Fintype Q]
    (B e : ℝ → E) (δ bLip C L : ℝ) (hδ : 0 < δ) (closed : B 0 = B 1)
    (hC : 0 ≤ C) (hL : 0 ≤ L) (gap : ((2:ℝ)^(2*Fintype.card Q)-1)*bLip < L)
    (unit : ∀ s, ‖e s‖ = 1) (baseLip : ∀ s t, ‖B s - B t‖ ≤ bLip*|s-t|)
    (dirLip : ∀ s t, ‖e s - e t‖ ≤ C*|s-t|) :
    {n : ℕ | 0 < n ∧ AdmitsStable T Q (periodicCurve n L B e) δ}.Finite := by
  classical
  let M : ℝ := 2*(Fintype.card T:ℝ)
  let H : ℝ := 2^(2*Fintype.card Q)-1
  let low := δ/(M+1)
  let K := H*(L*(4+C/2)*M)/(L-H*bLip)
  have lpos : 0 < low := div_pos hδ (by dsimp [M]; positivity)
  obtain ⟨N,hN⟩ := exists_nat_gt (K/low)
  apply (Set.finite_lt_nat N).subset
  intro n hn
  obtain ⟨hn, a, b, wide, X, kind, onto, same, neutral, mass⟩ := hn
  have hab : a < b := by linarith
  have raw := X.stable_window_bound hn hab kind onto B e (periodicCurve n L B e)
    (periodicCurve_periodic n L B e) bLip C L (fun _ hs => periodicCurve_chart hn L B e closed hs)
    hC hL gap unit baseLip dirLip same neutral mass
  have cap : low ≤ K/(n:ℝ) := by
    apply (div_le_div_of_nonneg_right wide (by dsimp [M]; positivity) : low ≤ (b-a)/(M+1)).trans
    apply raw.trans_eq
    dsimp [K,H,M]
    ring
  have h := (le_div_iff₀ (Nat.cast_pos.mpr hn)).mp cap
  have h' : (n:ℝ) ≤ K/low := (le_div_iff₀ lpos).mpr (by simpa only [mul_comm] using h)
  exact_mod_cast h'.trans_lt hN

/-- A uniform upper bound on the actual tile count suffices. The type count
and the positive time width are fixed. -/
theorem finite_stable_meshes_bounded_tiles (M q : ℕ) (B e : ℝ → E) (δ bLip C L : ℝ)
    (hδ : 0 < δ) (closed : B 0 = B 1) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (gap : ((2:ℝ)^(2*q)-1)*bLip < L) (unit : ∀ s, ‖e s‖ = 1)
    (baseLip : ∀ s t, ‖B s - B t‖ ≤ bLip*|s-t|)
    (dirLip : ∀ s t, ‖e s - e t‖ ≤ C*|s-t|) :
    {n : ℕ | 0 < n ∧ ∃ m ≤ M, AdmitsStable (Fin m) (Fin q) (periodicCurve n L B e) δ}.Finite := by
  have each (m : ℕ) : {n : ℕ | 0 < n ∧ AdmitsStable (Fin m) (Fin q) (periodicCurve n L B e) δ}.Finite :=
    finite_stable_meshes (Fin m) (Fin q) B e δ bLip C L hδ closed hC hL (by simpa using gap)
      unit baseLip dirLip
  apply ((Set.finite_le_nat M).biUnion (fun m _ => each m)).subset
  rintro n ⟨h, m, hm, ok⟩
  exact Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨hm, ⟨h,ok⟩⟩⟩

#print axioms maximal_representatives
#print axioms Tiles.stable_window_bound
#print axioms finite_stable_meshes_bounded_tiles

end Marsh.TileSweepWindow

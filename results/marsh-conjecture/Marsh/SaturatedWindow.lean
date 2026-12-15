import Mathlib.Data.Fintype.Card
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith

/-! Finite merging of anchors in a right-hand time window, and saturation of
the set of chord values. No bound on anchor multiplicity at other times. -/
namespace Marsh.SaturatedWindow

open Finset Function
universe u v z

private theorem common_right_window {τ : Type u} [LinearOrder τ] {s T : τ} (hs : s < T)
    {A : Type v} (keys : Finset A) (test : A → τ → Prop)
    (each : ∀ i ∈ keys, ∃ r, s < r ∧ r ≤ T ∧ ∀ t, s < t → t ≤ r → test i t) :
    ∃ r, s < r ∧ r ≤ T ∧ ∀ t, s < t → t ≤ r → ∀ i ∈ keys, test i t := by
  classical
  induction keys using Finset.induction_on with
  | empty => exact ⟨T,hs,le_rfl,by simp⟩
  | @insert a keys ha ih =>
    obtain ⟨u,hu,huT,h₁⟩ := each a (by simp)
    obtain ⟨v,hv,hvT,h₂⟩ := ih (fun i hi => each i (mem_insert_of_mem hi))
    refine ⟨min u v,lt_min hu hv,(min_le_left ..).trans huT,?_⟩
    intro t st tr i hi
    rcases mem_insert.mp hi with rfl | hmem
    · exact h₁ _ st (tr.trans (min_le_left ..))
    · exact h₂ _ st (tr.trans (min_le_right ..)) _ hmem

/-- All pairs of finitely many old arcs stabilize at once. The type of the
container may depend on the time and no bound on its cardinality is needed. -/
theorem simultaneous_merge_status {τ : Type u} [LinearOrder τ] {s T : τ} (hs : s < T)
    {A : Type v} [Fintype A] {Container : τ → Type z} (whereAt : ∀ t, A → Container t)
    (merge : ∀ {r t i j}, s < r → r ≤ t → t ≤ T →
      whereAt r i = whereAt r j → whereAt t i = whereAt t j) :
    ∃ r, s < r ∧ r ≤ T ∧ ∀ t, s < t → t ≤ r → ∀ i j,
      (whereAt t i = whereAt t j ↔ ∀ u, s < u → u ≤ T → whereAt u i = whereAt u j) := by
  classical
  let test := fun (p : A × A) t => whereAt t p.1 = whereAt t p.2 ↔
    ∀ u, s < u → u ≤ T → whereAt u p.1 = whereAt u p.2
  have each (p : A × A) : ∃ r, s < r ∧ r ≤ T ∧ ∀ t, s < t → t ≤ r → test p t := by
    by_cases h : ∀ u, s < u → u ≤ T → whereAt u p.1 = whereAt u p.2
    · exact ⟨T,hs,le_rfl,fun _ ht htT => ⟨fun _ => h, fun _ => h _ ht htT⟩⟩
    · push Not at h
      obtain ⟨r,hr,hrT,hd⟩ := h
      exact ⟨r,hr,hrT,fun _ ht htr => ⟨fun he => (hd (merge ht htr hrT he)).elim,
        fun all => all _ ht (htr.trans hrT)⟩⟩
  obtain ⟨r,hr,hrT,h⟩ := common_right_window hs (univ : Finset (A × A)) test (fun p _ => each p)
  exact ⟨r,hr,hrT,fun t ht htr i j => h t ht htr (i,j) (mem_univ _)⟩

section Saturation
variable {A : Type u} [Fintype A] {V : Type v} [PseudoMetricSpace V]

/-- A finite set of at most |A| chords hitting |A| disjoint neighborhoods has
exactly one value per neighborhood, independently of the number of tiles. -/
theorem saturated_chords (chords : Finset V) (old anchor : A → V) (ε : ℝ)
    (separated : ∀ i j, i ≠ j → 2 * ε < dist (old i) (old j))
    (near : ∀ i, dist (old i) (anchor i) ≤ ε) (present : ∀ i, anchor i ∈ chords)
    (bound : chords.card ≤ Fintype.card A) :
    (∀ x ∈ chords, ∃ i, anchor i = x) ∧
    (∀ i x, x ∈ chords → dist (old i) x ≤ ε → x = anchor i) := by
  classical
  have distinct {i j : A} {x : V} (hi : dist (old i) x ≤ ε) (hj : dist (old j) x ≤ ε) : i = j := by
    by_contra hn
    have low := separated i j hn
    have up := dist_triangle_right (old i) (old j) x
    linarith
  have inj : Injective anchor := by
    intro i j h
    exact distinct (near i) (h ▸ near j)
  have incl : univ.image anchor ⊆ chords := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact present i
  have eq : univ.image anchor = chords := eq_of_subset_of_card_le incl (by simpa [card_image_of_injective _ inj] using bound)
  have cover (x : V) (hx : x ∈ chords) : ∃ i, anchor i = x := by
    rw [← eq] at hx
    simpa using hx
  refine ⟨cover,?_⟩
  intro i x hx hd
  obtain ⟨j,rfl⟩ := cover _ hx
  rw [distinct hd (near j)]

theorem no_short_chord (chords : Finset V) (old anchor : A → V) (ε δ : ℝ) (origin : V)
    (separated : ∀ i j, i ≠ j → 2 * ε < dist (old i) (old j))
    (near : ∀ i, dist (old i) (anchor i) ≤ ε) (present : ∀ i, anchor i ∈ chords)
    (bound : chords.card ≤ Fintype.card A) (nonzero : ∀ i, δ + ε < dist (old i) origin) :
    ∀ x ∈ chords, δ < dist x origin := by
  intro x hx
  obtain ⟨i,rfl⟩ := (saturated_chords chords old anchor ε separated near present bound).1 x hx
  have upper := dist_triangle (old i) (anchor i) origin
  have lower := nonzero i
  have close := near i
  linarith

end Saturation

#print axioms simultaneous_merge_status
#print axioms saturated_chords
#print axioms no_short_chord

end Marsh.SaturatedWindow

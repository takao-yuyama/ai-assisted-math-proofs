import KanazawaSalvati.FiniteRank.Chains

namespace WellNestedWordProblem.MCFG.FiniteRank

open WellNestedWordProblem.MCFG.RankThree Set BigOperators

abbrev End (r : ℕ) := Fin r × Bool

def coord {r : ℕ} (p : Fin r → Span) (i : End r) : ℝ :=
  if i.2 then (p i.1).2 else (p i.1).1

def advance {r : ℕ} (p : Fin r → Span) (i : End r) : ℝ :=
  if i.2 then -(p i.1).2 else (p i.1).1

theorem continuous_coord {r : ℕ} (i : End r) : Continuous (fun p : Layout 7 r => coord p.spans i) := by
  rcases i with ⟨i,b⟩
  cases b
  · exact (Layout.continuous_spans i).fst
  · exact (Layout.continuous_spans i).snd

theorem continuous_advance {r : ℕ} (i : End r) : Continuous (fun p : Layout 7 r => advance p.spans i) := by
  rcases i with ⟨i,b⟩
  cases b
  · exact (Layout.continuous_spans i).fst
  · exact (Layout.continuous_spans i).snd.neg

theorem coord_mem {r : ℕ} (p : Layout 7 r) (i : End r) : coord p.spans i ∈ Icc 0 7 := by
  rcases i with ⟨i,b⟩
  cases b
  · exact ⟨p.lower i,(p.valid_span i).trans (p.upper i)⟩
  · exact ⟨(p.lower i).trans (p.valid_span i),p.upper i⟩

theorem wide_distance {r : ℕ} {p : Layout 7 r} {d : ℝ} (hp : Wide p d)
    (i j : End r) (hne : i ≠ j) :
    coord p.spans i + d < coord p.spans j ∨ coord p.spans j + d < coord p.spans i := by
  rcases i with ⟨i,b⟩
  rcases j with ⟨j,c⟩
  rcases lt_trichotomy i j with h | rfl | h
  · left
    have hh := hp.2 i j h
    have h₁ := p.valid_span i; have h₂ := p.valid_span j
    unfold Span.Valid at h₁ h₂
    cases b <;> cases c <;> simp only [coord,↓reduceIte,Bool.false_eq_true] <;> linarith
  · have hh := hp.1 i
    unfold Span.length at hh
    cases b <;> cases c
    · exact (hne rfl).elim
    · left; change (p.spans i).1 + d < (p.spans i).2; linarith
    · right; change (p.spans i).1 + d < (p.spans i).2; linarith
    · exact (hne rfl).elim
  · right
    have hh := hp.2 j i h
    have h₁ := p.valid_span i; have h₂ := p.valid_span j
    unfold Span.Valid at h₁ h₂
    cases b <;> cases c <;> simp only [coord,↓reduceIte,Bool.false_eq_true] <;> linarith

theorem sum_advance {r : ℕ} (p : Fin r → Span) : ∑ i : End r, advance p i = -mass p := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,advance,↓reduceIte,Bool.false_eq_true,
    mass,Span.length,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem sum_signed {r : ℕ} (γ : PlanePath) (p : Fin r → Span) :
    (∑ i : End r, if i.2 then γ (coord p i) else -γ (coord p i)) = displacement γ p := by
  simp [Fintype.sum_prod_type,coord,displacement,sub_eq_add_neg]

theorem step_sum {r : ℕ} {T : ℝ} {S : Slices r T} {γ : PlanePath} (h : IsChain γ S)
    (s t : Icc (0:ℝ) T) :
    ∑ i : End r, (advance (S t).spans i-advance (S s).spans i) = t.val-s.val := by
  rw [Finset.sum_sub_distrib,sum_advance,sum_advance,h.mass_eq,h.mass_eq]; ring

/-- Matching the two layouts bounds each endpoint's travel by the total loss. -/
theorem travel {r : ℕ} {p q : Layout 7 r}
    (h : ∀ i, (p.spans i).1 ≤ (q.spans i).1 ∧ (q.spans i).2 ≤ (p.spans i).2) :
    ∀ i : End r, |coord q.spans i-coord p.spans i| = advance q.spans i-advance p.spans i ∧
      advance q.spans i-advance p.spans i ≤ mass p.spans-mass q.spans := by
  have ha (i : End r) : 0 ≤ advance q.spans i-advance p.spans i := by
    rcases i with ⟨i,b⟩
    cases b
    · exact sub_nonneg.mpr (h i).1
    · exact sub_nonneg.mpr (neg_le_neg (h i).2)
  intro i
  constructor
  · rcases i with ⟨i,b⟩
    cases b
    · exact abs_of_nonneg (sub_nonneg.mpr (h i).1)
    · change |(q.spans i).2-(p.spans i).2| = -(q.spans i).2 - -(p.spans i).2
      rw [abs_of_nonpos (sub_nonpos.mpr (h i).2)]; ring
  · have hh := Finset.single_le_sum (s := Finset.univ) (fun j _ => ha j) (Finset.mem_univ i)
    rw [Finset.sum_sub_distrib,sum_advance,sum_advance] at hh
    linarith

/-- The right-hand window is uniform over all chains with the stated
separation at its starting time. The original slot indices are retained. -/
theorem window_of_wide {r : ℕ} {T : ℝ} {γ : PlanePath} {S : Slices r T}
    (h : IsChain γ S) (s t : Icc (0:ℝ) T) (hst : s ≤ t)
    (hp : Wide (S s) (3*(t.val-s.val))) :
    ∃ W : StableEnds γ r s.val t.val,
      ∀ u : Icc s.val t.val, W.spans u = (S ⟨u,s.prop.1.trans u.prop.1,u.prop.2.trans t.prop.2⟩).spans := by
  let j (u : Icc s.val t.val) : Icc (0:ℝ) T := ⟨u,s.prop.1.trans u.prop.1,u.prop.2.trans t.prop.2⟩
  have hD : 0 ≤ t.val-s.val := sub_nonneg.mpr hst
  have ha (u : Icc s.val t.val) := match_layout (S s) (S (j u)) (wide_mono hp (by positivity))
    (h.nested (show s ≤ j u from u.prop.1)) (fun i => by
      rw [h.mass_eq,h.mass_eq]; dsimp [j]; linarith [hp.1 i,u.prop.2])
  have hs (u : Icc s.val t.val) (i k : Fin r) (hik : i < k) :
      ((S (j u)).spans i).2 < ((S (j u)).spans k).1 := by
    linarith [(ha u i).2.2,(ha u k).2.1,hp.2 i k hik]
  have hu (u : Icc s.val t.val) (i : Fin r) :
      t.val-s.val < ((S (j u)).spans i).length := by
    have hh := travel (fun i => (ha u i).2)
    have h₁ := (hh (i,false)).2; have h₂ := (hh (i,true)).2
    simp only [advance,↓reduceIte,Bool.false_eq_true,h.mass_eq] at h₁ h₂
    have h₃ := hp.1 i
    dsimp [j] at h₁ h₂
    unfold Span.length at *
    linarith [u.prop.2]
  have sub {u v : Icc s.val t.val} (h' : u ≤ v) := match_layout (S (j u)) (S (j v))
    (show Wide _ 0 from ⟨fun i => hD.trans_lt (hu u i),fun i k hik => by simpa using hs u i k hik⟩)
    (h.nested (show j u ≤ j v from h')) (fun i => by
      rw [h.mass_eq,h.mass_eq]; dsimp [j]; linarith [hu u i,u.prop.1,v.prop.2])
  refine ⟨{ spans := fun u => (S (j u)).spans
            valid := fun u i => (ha u i).1
            separate := hs
            bounds := fun u i => ⟨(S (j u)).lower i,(S (j u)).upper i⟩
            mass_eq := fun u => h.mass_eq _
            balance := fun u => h.balance _
            ends_mono := fun i _ _ huv => (sub huv i).2.1
            ends_anti := fun i _ _ huv => (sub huv i).2.2 },fun _ => rfl⟩

end WellNestedWordProblem.MCFG.FiniteRank

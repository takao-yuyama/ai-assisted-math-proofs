import Edt0lWordProblem.PolynomialExchange
import Edt0lWordProblem.Discrepancy
import Mathlib.Data.Set.Finite.Lattice

/-!
# Reduction of the torsion assertion to the obstruction for balanced masks
-/

namespace Edt0lWordProblem

variable {G : Type*} [Group G] {L R : Type*} {D : ℕ}

private theorem finite_replacements {f : FreeMonoid Bool →* G} [Finite L] [Finite R]
    (E : ChunkExchange f L R D) :
    ∃ B : ℕ, ∀ w hw t, ∃ z : L → List Bool, (∀ a, (z a).length ≤ B) ∧
      f (FreeMonoid.ofList (((E.run w hw).chunks t).flatMap z)) = 1 ∧
      ∀ a ∈ (E.run w hw).chunks t, ((E.run w hw).yield t a).length ≤ 1 →
        (E.run w hw).yield t a = z a := by
  classical
  let T := {r : R // ∃ w hw t, E.record w hw t = r}
  have hit : ∀ r : T, ∃ w hw t, E.record w hw t = r.val := fun r => r.property
  choose word unit time eq using hit
  let repl := fun r : T => (E.run (word r) (unit r)).yield (time r)
  obtain ⟨B,hB⟩ := (Set.finite_range (fun p : T × L => (repl p.1 p.2).length)).bddAbove
  refine ⟨B, ?_⟩
  intro w hw t
  let r : T := ⟨E.record w hw t, w,hw,t,rfl⟩
  exact ⟨repl r, fun a => hB ⟨(r,a),rfl⟩, E.exchange w _ hw _ t _ (eq r).symm⟩

theorem ChunkExchange.masked [Finite L] [Finite R] {g : G}
    (E : ChunkExchange (cyclicEval g) L R D) (hg : ¬ IsOfFinOrder g) : Masked := by
  classical
  let := Fintype.ofFinite L
  obtain ⟨B,small⟩ := finite_replacements E
  refine ⟨Fintype.card L * B,Fintype.card L * D + 1,Fintype.card L * 2 + 1,?_⟩
  intro w h
  have unit : cyclicEval g (FreeMonoid.ofList w) = 1 := by
    rw [cyclicEval_eq, show imbalance w = 0 by unfold imbalance; omega, zpow_zero]
  let s := E.run w unit
  have empty : s.sweep.positions 0 = ∅ := by
    ext p
    simp [Chunks.sweep]
  refine ⟨⟨s.sweep.positions,empty,s.sweep.positions_full,s.sweep.positions_mono,
    fun t => Finset.filter_subset _ _,s.step_card,?_,s.sweep.exists_intervals_positions⟩⟩
  rintro (_|t)
  · simp [empty]; exact mul_nonneg (by simp) (by simp)
  obtain ⟨z,b,ok,short⟩ := small w unit t
  apply s.balance t B z short b
  apply (injective_zpow_iff_not_isOfFinOrder.mpr hg)
  dsimp only
  rw [zpow_zero, ← cyclicEval_eq]
  exact ok

/-- An infinite order element and an EDT0L word problem would give the
same uniform mask bounds for all balanced two-letter words. -/
theorem HasEDT0LWordProblem.masked [Infinite G] (h : HasEDT0LWordProblem G)
    {g : G} (hg : ¬ IsOfFinOrder g) : Masked := by
  obtain ⟨L,R,hL,hR,D,⟨E⟩⟩ := h.exists_chunkExchange_bool (cyclicEval g)
  exact E.masked hg

end Edt0lWordProblem

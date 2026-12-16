import WellNestedWordProblem.MalnormalSpecialQuotients.AlternatingCorridor
import WellNestedWordProblem.MalnormalSpecialQuotients.QuasigeodesicTracking

/-! When long turns follow a path that stays in one collar,
the overlap bound forces every one of those turns into that
same collar. A reduced joining path then uses at most one turn. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex
noncomputable section

variable {V I : Type} {D : Distance V}

/-- This is the metric step in the no-backtracking argument.
The route is assumed to have distinct consecutive collar labels. -/
theorem long_turns_stay_in_tracked_collar
    (C : I→Set V) (a : I) (R K n : ℕ)
    (overlap : ∀ i, i≠a → OverlapBound D (C i) (C a) K R)
    (label : ℕ→I) (turn : ℕ→Arc D) (target : Arc D)
    (insideTarget : ∀ j≤target.n,target.v j∈C a)
    (long : ∀ i<n,R<(turn i).n)
    (insideTurns : ∀ i<n,∀ j≤(turn i).n,(turn i).v j∈C (label i))
    (tracks : ∀ i<n,∀ j≤(turn i).n,∃ k≤target.n,D.d ((turn i).v j) (target.v k)≤K) :
    ∀ i<n,label i=a := by
  intro i valid
  by_contra wrong
  have atEnds (j : ℕ) (hj : j≤(turn i).n) :
      (turn i).v j∈Superconvex.neighborhood D (C (label i)) K∩Superconvex.neighborhood D (C a) K := by
    obtain ⟨k,within,close⟩ := tracks i valid j hj
    exact ⟨⟨(turn i).v j,insideTurns i valid j hj,(D.refl _).le.trans (Nat.zero_le _)⟩,
      ⟨target.v k,insideTarget k within,close⟩⟩
  have small := overlap (label i) wrong _ (atEnds 0 (Nat.zero_le _))
    _ (atEnds (turn i).n (le_refl _))
  change D.d (turn i).first (turn i).last≤R at small
  rw [(turn i).endpoints] at small
  exact ((long i valid).not_ge) small

theorem reduced_long_turn_path_returns_to_collar_at_most_once
    (C : I→Set V) (a : I) (R K n : ℕ)
    (overlap : ∀ i, i≠a → OverlapBound D (C i) (C a) K R)
    (label : ℕ→I) (turn : ℕ→Arc D) (target : Arc D)
    (insideTarget : ∀ j≤target.n,target.v j∈C a)
    (long : ∀ i<n,R<(turn i).n)
    (insideTurns : ∀ i<n,∀ j≤(turn i).n,(turn i).v j∈C (label i))
    (tracks : ∀ i<n,∀ j≤(turn i).n,∃ k≤target.n,D.d ((turn i).v j) (target.v k)≤K)
    (reduced : ∀ i,i+1<n → label i≠label (i+1)) :
    n≤1 := by
  by_contra fail
  have known := long_turns_stay_in_tracked_collar C a R K n overlap label turn target insideTarget long insideTurns tracks
  exact reduced 0 (by omega) ((known 0 (by omega)).trans ((known 1 (by omega)).symm))

theorem reduced_quasigeodesic_turns_in_a_collar
    (δ B P : ℕ) (hyp : Rips.FourPoint D δ) :
    ∃ K : ℕ, ∀ (C : I→Set V) (a : I) (R n : ℕ)
      (_overlap : ∀ i, i≠a → OverlapBound D (C i) (C a) K R)
      (label : ℕ→I) (turn : ℕ→Arc D) (path : Tracking.QuasiPath D B P) (target : Arc D),
      target.first=path.v 0 → target.last=path.v path.n →
      (∀ j≤target.n,target.v j∈C a) →
      (∀ i<n,R<(turn i).n) →
      (∀ i<n,∀ j≤(turn i).n,(turn i).v j∈C (label i)) →
      (∀ i<n,∀ j≤(turn i).n,∃ k≤path.n,path.v k=(turn i).v j) →
      (∀ i,i+1<n → label i≠label (i+1)) → n≤1 := by
  obtain ⟨K,track⟩ := Tracking.tracks δ B P hyp
  refine ⟨K,?_⟩
  intro C a R n overlap label turn path target before after stays long inside along reduced
  apply reduced_long_turn_path_returns_to_collar_at_most_once C a R K n overlap label turn target
    stays long inside ?_ reduced
  intro i hi j hj
  obtain ⟨k,small,read⟩ := along i hi j hj
  rw [←read]
  exact track path target before after k small

end
end WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts.reduced_long_turn_path_returns_to_collar_at_most_once

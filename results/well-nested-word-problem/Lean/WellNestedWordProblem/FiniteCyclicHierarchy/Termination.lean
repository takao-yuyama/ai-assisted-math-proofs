import WellNestedWordProblem.FiniteCyclicHierarchy.BadModels

/-! If every geometric successor destroys a pair in some minimal
family, there cannot be a sequence of such successors. -/

namespace WellNestedWordProblem.FiniteCyclicHierarchy.BadModel

open WellNestedWordProblem.FiniteCyclicHierarchy.StablePairs
variable {G : Type} [Group G]

noncomputable def initialMark (M : BadModel G) : G × M.P.Orbits ≃ M.IndFace := by
  let _ := M.P.faceAction
  let rep : M.P.Orbits → M.P.Face := Quotient.out
  have orbits : Function.Bijective (fun i : M.P.Orbits => (⟦rep i⟧ : M.P.Orbits)) :=
    (show (fun i : M.P.Orbits => (⟦rep i⟧ : M.P.Orbits)) = id from funext Quotient.out_eq) ▸
      Function.bijective_id
  exact Equiv.ofBijective (fun a => M.inCopy a.1 (rep a.2))
    (Induced.marking_bijective M.toRoot rep orbits M.P.face_free)

theorem initialMark_mul (M : BadModel G) (a g : G) (i : M.P.Orbits) :
    M.initialMark (a * g, i) = a • M.initialMark (g, i) := rfl

theorem no_infinite_descent (M : ℕ → BadModel G) (move : ∀ n, Move (M n) (M (n + 1)))
    (fails : ∀ n, ¬ ∀ W : Finset (M n).P.Face, MinimalLive (M n).P.complex.FollowsFace W →
      ∀ p ∈ W, ∀ q ∈ W, (M n).P.complex.FollowsFace p q →
        (M (n + 1)).follows ((move n).back.symm ((M n).inCopy 1 p))
          ((move n).back.symm ((M n).inCopy 1 q))) : False := by
  classical
  let I := (M 0).P.Orbits
  let mark : (n : ℕ) → G × I ≃ (M n).IndFace :=
    Nat.rec (motive := fun n => G × I ≃ (M n).IndFace) (M 0).initialMark
      (fun n start => start.trans (move n).back.symm)
  have equiv (n : ℕ) (a g : G) (i : I) : mark n (a * g, i) = a • mark n (g, i) := by
    induction n with
    | zero => exact (M 0).initialMark_mul a g i
    | succ n ih =>
      change (move n).back.symm (mark n (a * g, i)) = a • (move n).back.symm (mark n (g, i))
      rw [ih, (move n).symm_equivariant]
  let R (n : ℕ) (x y : G × I) := (M n).follows (mark n x) (mark n y)
  have REquiv (n : ℕ) (a g h : G) (i j : I) :
      R n (a * g, i) (a * h, j) ↔ R n (g, i) (h, j) := by
    change (M n).follows (mark n (a * g, i)) (mark n (a * h, j)) ↔ _
    rw [equiv, equiv]
    exact (M n).P.followsInd_move (M n).toRoot a _ _
  have RFree (n : ℕ) (i j : I) (g h : G) (first : R n (1, i) (g, j))
      (second : R n (1, i) (h, j)) : g = h := by
    have eqG : mark n (g, j) = g • mark n (1, j) := by
      simpa only [mul_one] using equiv n g 1 j
    have eqH : mark n (h, j) = h • mark n (1, j) := by
      simpa only [mul_one] using equiv n h 1 j
    change (M n).follows (mark n (1, i)) (mark n (g, j)) at first
    change (M n).follows (mark n (1, i)) (mark n (h, j)) at second
    rw [eqG] at first
    rw [eqH] at second
    exact (M n).P.followsInd_free (M n).toRoot _ _ g h first second
  have advance (n : ℕ) : Advances (R n) (R (n + 1)) :=
    advances_via_equiv (mark n) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (move n).advances
  let _ : Finite I := (M 0).P.finiteOrbits
  obtain ⟨N, stable⟩ := eventually_minimalLive_stable R
    (eventually_stableAt_iff R REquiv RFree) advance
  refine fails N (fun W minimal p hp q hq step => ?_)
  let _ := (M N).P.faceAction
  let copy : (M N).P.Face ↪ (M N).IndFace :=
    ⟨(M N).inCopy 1, fun _ _ => Induced.fixedCopy_inj (M N).toRoot (M N).injective 1⟩
  let e : (M N).P.Face ↪ G × I := copy.trans (mark N).symm.toEmbedding
  have equivRel (x y : (M N).P.Face) :
      R N (e x) (e y) ↔ (M N).P.complex.FollowsFace x y := by
    change (M N).follows (mark N ((mark N).symm ((M N).inCopy 1 x)))
      (mark N ((mark N).symm ((M N).inCopy 1 y))) ↔ _
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact (M N).inCopy_follows 1 x y
  have lifted := (minimalLive_map_iff e (fun x _ y _ => equivRel x y)).mpr minimal
  have persists := stable N le_rfl _ lifted (e p) (Finset.mem_map_of_mem e hp)
    (e q) (Finset.mem_map_of_mem e hq) ((equivRel p q).mpr step) (N + 1) (Nat.le_succ _)
  change (M (N + 1)).follows
    ((move N).back.symm (mark N ((mark N).symm ((M N).inCopy 1 p))))
    ((move N).back.symm (mark N ((mark N).symm ((M N).inCopy 1 q)))) at persists
  rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at persists

end WellNestedWordProblem.FiniteCyclicHierarchy.BadModel

#print axioms WellNestedWordProblem.FiniteCyclicHierarchy.BadModel.no_infinite_descent

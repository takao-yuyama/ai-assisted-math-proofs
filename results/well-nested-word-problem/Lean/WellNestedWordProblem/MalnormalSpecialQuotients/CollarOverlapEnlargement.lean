import WellNestedWordProblem.MalnormalSpecialQuotients.ShortcutCorners

/-! Bounded overlap at the hyperbolicity scale bounds the
overlap at every larger radius. Only the two ends of a
geodesic between overlap points have to be discarded. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex
variable {V : Type} {D : Distance V} {A B : Set V}

theorem overlap_enlarges_for_convex_sets
    (geo : Geodesic D) (δ M r : ℕ) (hyp : Rips.FourPoint D δ)
    (aConvex : SetConvex D A 0) (bConvex : SetConvex D B 0)
    (overlap : OverlapBound D A B (4*δ) M) :
    OverlapBound D A B r (M+2*(r+4*δ+1)) := by
  intro x hx y hy
  obtain ⟨p,first,last,len⟩ := geo x y
  let k := r+4*δ+1
  by_cases short : p.n≤2*k
  · omega
  change ¬ p.n≤2*k at short
  have interior (j : ℕ) (left : r+4*δ<j) (right : j+r+4*δ<p.n) :
      p.v j∈Superconvex.neighborhood D A (4*δ) ∩ Superconvex.neighborhood D B (4*δ) := by
    refine ⟨?_,?_⟩
    · simpa only [Nat.zero_add] using middle geo δ 0 hyp A aConvex p r j
        (first.symm ▸ hx.1) (last.symm ▸ hy.1) left right
    · simpa only [Nat.zero_add] using middle geo δ 0 hyp B bConvex p r j
        (first.symm ▸ hx.2) (last.symm ▸ hy.2) left right
  have hit₁ := interior k (by dsimp [k]; omega) (by dsimp [k] at *; omega)
  have hit₂ := interior (p.n-k) (by dsimp [k] at *; omega) (by dsimp [k] at *; omega)
  have close := overlap _ hit₁ _ hit₂
  rw [p.iso _ _ (by omega) (Nat.sub_le ..)] at close
  omega

end WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts.overlap_enlarges_for_convex_sets

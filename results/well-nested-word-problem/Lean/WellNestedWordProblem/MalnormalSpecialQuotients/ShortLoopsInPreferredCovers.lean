import WellNestedWordProblem.MalnormalSpecialQuotients.PreferredBasedCarrierModel
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWallColors
import WellNestedWordProblem.CubicalGeometry.LongFillings
import WellNestedWordProblem.MalnormalSpecialQuotients.PeripheralFrame

/-! Short nontrivial Artin loops may be excluded at every
basepoint in all subsequent based covers, by one normal
kernel chosen before the preferred carriers. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot

variable {L V : Type} [Fintype L] {E : L → L → Prop}
variable (X : Local E V)

theorem normal_artin_kernel_excludes_short_loops_in_based_covers
    (R : ℕ) (given : FiniteIndexNormalSubgroup (Artin E)) :
    ∃ N : FiniteIndexNormalSubgroup (Artin E), N.toSubgroup ≤ given.toSubgroup ∧
      ∀ (J : Subgroup (Artin E)), J ≤ N.toSubgroup →
        ∀ (P : Peripheral (basedModel X J)) {x : P.W} {g : Artin E},
          Path P.Y x g x → size E g ≤ R → g = 1 := by
  classical
  let _ : Group.ResiduallyFinite (Artin E) := (Artin.good_artin L E).1
  let bad := (finite_ball E R).toFinset.erase 1
  obtain ⟨M,avoid⟩ := WellNestedWordProblem.CubicalGeometry.Depth.avoid bad (by simp [bad])
  let N := given ⊓ M
  refine ⟨N,inf_le_left,?_⟩
  intro J small P x g path length
  let v := (P.vertex x).1
  let q := (P.vertex x).2
  have loop : g ∈ loops (basedModel X J) (v,q) := by
    change Path (basedModel X J) (v,q) g (v,q)
    exact P.map_path path
  have keep : g • q = q := by
    rw [action_cover_loops X v q] at loop
    exact loop.2
  let a := q.out
  have read : (QuotientGroup.mk a : Artin E ⧸ J) = q := Quotient.out_eq q
  rw [←read] at keep
  change (QuotientGroup.mk (g*a) : Artin E ⧸ J) = QuotientGroup.mk a at keep
  have reduced : a⁻¹*g*a ∈ J := by
    have inside := J.inv_mem (QuotientGroup.eq.mp keep)
    rwa [show ((g*a)⁻¹*a)⁻¹ = a⁻¹*g*a by group] at inside
  have back : a*(a⁻¹*g*a)*a⁻¹ = g := by group
  have member : g ∈ M.toSubgroup := back ▸ M.isNormal'.conj_mem _ (small reduced).2 a
  by_contra diff
  exact avoid g (Finset.mem_erase.mpr ⟨diff,(finite_ball E R).mem_toFinset.mpr length⟩) member

end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.normal_artin_kernel_excludes_short_loops_in_based_covers

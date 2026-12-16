import WellNestedWordProblem.RelativeSurfaceMaps.ComponentEuler
import WellNestedWordProblem.RelativeSurfaceMaps.RigidReplacement

/-! The Euler-characteristic gain of Wilton's rigid-vertex replacement,
computed for the actual component groups of the copied forest. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies

open MullerSchupp.GroupTree WellNestedWordProblem.BassSerre WellNestedWordProblem.BassSerre.CyclicVertex WNPlane.FreeFactors
open scoped BigOperators
attribute [local instance] WNPlane.projectInstance
attribute [local instance] Classical.propDecidable

noncomputable section

variable {G V : Type} [Group G] {t : Rooted V} {a : Action G V t} {d : Domain a}
variable [Fintype (Orbit a)] [Fintype (EdgeClass a)]
variable {X : Orbit a → Type} [∀ o, Fintype (X o)]

namespace Placement

variable {M : PartialMatching d} [∀ j, Finite (M.VertexCopy j)] (B : Placement M)

def totalEuler (basis : ∀ o, Fix a (d.point o) ≃* FreeGroup (X o))
    (no : NoInversion a) : ℤ :=
  letI := @Fintype.ofFinite _ B.finite_component_orbits
  ∑ q : B.ComponentOrbit, ((B.componentRank q.out basis no : ℤ) - 1)

set_option maxHeartbeats 1450000 in
/-- Summing over the actual component stabilizers counts the negative
Euler weight of each retained vertex copy exactly once. -/
theorem total_euler [IsFreeGroup G]
    (basis : ∀ o, Fix a (d.point o) ≃* FreeGroup (X o)) (no : NoInversion a)
    (cyclic : ∀ e : Edge t, ∃ z : Rim (a := a) e,
      (∀ h : Rim (a := a) e, ∃ n : ℤ, z ^ n = h) ∧ ¬ IsOfFinOrder (z : G)) :
    B.totalEuler basis no =
      ∑ j, (Nat.card (M.VertexCopy j) : ℤ) * ((Nat.card (X j) : ℤ) - 1) := by
  let _ := B.finite_component_orbits
  let _ := Fintype.ofFinite B.ComponentOrbit
  let _ (q : B.ComponentOrbit) : Fintype (Orbit (B.componentTreeAction q.out)) :=
    @Fintype.ofFinite _ (B.finite_component_vertices q.out)
  let _ (j : Orbit a) : Fintype (M.VertexCopy j) := Fintype.ofFinite _
  let w (j : Orbit a) : ℤ := (Nat.card (X j) : ℤ) - 1
  change (∑ q : B.ComponentOrbit, ((B.componentRank q.out basis no : ℤ) - 1)) = _
  calc
    _ = ∑ q : B.ComponentOrbit, ∑ o : Orbit (B.componentTreeAction q.out), w (B.componentVertexBase q.out o) :=
      Finset.sum_congr rfl (fun q _ => B.component_euler q.out basis no cyclic)
    _ = ∑ z : Σ q : B.ComponentOrbit, Orbit (B.componentTreeAction q.out), w (B.componentVertexBase z.1.out z.2) :=
      (Fintype.sum_sigma (fun z : Σ q : B.ComponentOrbit, Orbit (B.componentTreeAction q.out) =>
        w (B.componentVertexBase z.1.out z.2))).symm
    _ = ∑ z : Σ j, M.VertexCopy j, w z.1 :=
      Fintype.sum_equiv B.componentVertexOrbits _ _ (fun z =>
        (congrArg w (B.component_vertex_orbits_label z.1 z.2)).symm)
    _ = _ := by
      rw [Fintype.sum_sigma (fun z : Σ j, M.VertexCopy j => w z.1)]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card, w]

end Placement

variable (d) (rigid : Orbit a → Prop)

local instance instFintypePorts_wNWiltonReplacementEuler (o : Orbit a) : Fintype (Ports d o) := Fintype.ofFinite _

/-- The excess contributed by each rigid vertex is its Euler weight
times the number of copies made for each omitted incidence. -/
theorem replacement_weight_sum (two : ∀ r : RigidVertex rigid, 2 ≤ valence (incidence d rigid) r)
    (w : Orbit a → ℤ) :
    (∑ o, (Nat.card (vertexCopies d rigid o) : ℤ) * w o) =
      (fullDegree d rigid : ℤ) * (∑ o, w o) +
        ∑ r : RigidVertex rigid, (multiplicity (incidence d rigid) r : ℤ) * w r.val := by
  rw [← Fintype.sum_subtype_add_sum_subtype (p := rigid) w,
    ← Fintype.sum_subtype_add_sum_subtype (p := rigid)
      (fun o => (Nat.card (vertexCopies d rigid o) : ℤ) * w o)]
  simp_rw [fun r : RigidVertex rigid => Nat.card_congr (rigidCopies d rigid r.val r.property),
    fun s : {o // ¬ rigid o} => (Nat.card_congr (wholeCopies d rigid s.val s.property)).trans (Nat.card_fin _),
    vertex_count (incidence d rigid) two, Nat.cast_add, add_mul, Finset.sum_add_distrib,
    mul_add, Finset.mul_sum]
  ring

set_option maxHeartbeats 1500000 in
/-- The normalized negative Euler characteristic of the actual copied
forest is strictly greater when at least one rigid vertex has positive
Euler weight and the others have nonnegative weight. -/
theorem replacement_euler_strict
    (B : Placement (replacement d rigid))
    {E : Type} [Fintype E] (ambient : FreeGroup E ≃* G)
    (basis : ∀ o, Fix a (d.point o) ≃* FreeGroup (X o)) (no : NoInversion a)
    (cyclic : ∀ e : Edge t, ∃ z : Rim (a := a) e,
      (∀ h : Rim (a := a) e, ∃ n : ℤ, z ^ n = h) ∧ ¬ IsOfFinOrder (z : G))
    (two : ∀ r : RigidVertex rigid, 2 ≤ valence (incidence d rigid) r)
    (nonnegative : ∀ r : RigidVertex rigid, 1 ≤ Nat.card (X r.val))
    (active : ∃ r : RigidVertex rigid, 1 < Nat.card (X r.val)) :
    letI (o : Orbit a) : Finite ((replacement d rigid).VertexCopy o) := vertexCopies_finite d rigid o
    (fullDegree d rigid : ℤ) * ((Nat.card E : ℤ) - 1) < B.totalEuler basis no := by
  classical
  let _ (o : Orbit a) : Finite ((replacement d rigid).VertexCopy o) := vertexCopies_finite d rigid o
  let _ : IsFreeGroup G := IsFreeGroup.ofMulEquiv ambient
  let w (o : Orbit a) : ℤ := (Nat.card (X o) : ℤ) - 1
  have original : (Nat.card E : ℤ) - 1 = ∑ o, w o := by
    choose z span infinite using fun q : EdgeClass a => cyclic (representative d q)
    have count := tree_euler d ambient no basis z span infinite
    have card : Nat.card (Σ o, X o) = ∑ o, Nat.card (X o) := by
      simp only [Nat.card_eq_fintype_card, Fintype.card_sigma]
    rw [card] at count
    have integer := congrArg (fun x : ℕ => (x : ℤ)) count
    push_cast at integer
    rw [show (∑ o, w o) = ∑ o, ((Nat.card (X o) : ℤ) - 1) from rfl, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [← Nat.card_eq_fintype_card]
    linarith
  obtain ⟨r, rank⟩ := active
  have positiveWeight : 0 < w r.val := by dsimp [w]; exact sub_pos.mpr (by exact_mod_cast rank)
  have given : ∀ r : RigidVertex rigid, 0 < (multiplicity (incidence d rigid) r : ℤ) :=
    fun r => by exact_mod_cast extra (incidence d rigid) two r
  have gain : 0 < ∑ r : RigidVertex rigid, (multiplicity (incidence d rigid) r : ℤ) * w r.val :=
    Finset.sum_pos' (fun s _ => mul_nonneg (given s).le (by
      exact sub_nonneg.mpr (by exact_mod_cast nonnegative s)))
      ⟨r, Finset.mem_univ r, mul_pos (given r) positiveWeight⟩
  rw [B.total_euler basis no cyclic, original]
  change (fullDegree d rigid : ℤ) * (∑ o, w o) < ∑ o, (Nat.card (vertexCopies d rigid o) : ℤ) * w o
  rw [replacement_weight_sum d rigid two w]
  linarith

end

end WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.Placement.total_euler
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.replacement_weight_sum
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.replacement_euler_strict

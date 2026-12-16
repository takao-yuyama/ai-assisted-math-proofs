import WellNestedWordProblem.AnnulusSplitting.CornerCandidates
import WellNestedWordProblem.AnnulusSplitting.ShiftedCrossing
import WNGeometryCyclicEndpoints
import Mathlib.Data.Int.LeastGreatest

/-! Normalize the conjugating element using powers of the period of
the middle axis, while keeping that axis and its signed ideal sides. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set Filter Topology WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusTranslateNormalization {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {m : Marking ev}

local notation "D" => liftedGraph v (1 : G)
local notation "X" => Boundary (Geometry.wordDistance m) (1 : G)

/-- The ray poles of an infinite-order element in the group used
by the regular cover. -/
theorem AxisPoles.nonempty_of_injective_zpow {a : G} (δ : ℕ)
    (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ) (live : Function.Injective (fun k : ℤ => a ^ k)) :
    Nonempty (AxisPoles m a) := by
  obtain ⟨pos, neg, _, forward, backward⟩ :=
    signed_power_endpoints m δ hyp (metricGroup_injective_zpowers live)
  rw [metricGroup_npowers] at forward backward
  exact ⟨⟨pos, neg, live, forward, backward⟩⟩

/-- In a torsion-free group, translating a pole pair to a disjoint
pair certifies that the translating element has its own poles. -/
theorem AxisPoles.nonempty_of_disjoint_translate {a g : G} (P : AxisPoles m a)
    (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ)
    (tf : ∀ h : G, IsOfFinOrder h → h = 1)
    (apart : Disjoint P.points (boundaryAction m δ hyp g '' P.points)) :
    Nonempty (AxisPoles m g) := by
  apply AxisPoles.nonempty_of_injective_zpow δ hyp
  apply injective_zpow_iff_not_isOfFinOrder.mpr
  intro finite
  rw [tf g finite, map_one] at apart
  change Disjoint P.points (id '' P.points) at apart
  rw [Set.image_id] at apart
  exact Set.disjoint_left.mp apart (show P.positive ∈ P.points from mem_insert _ _)
    (show P.positive ∈ P.points from mem_insert _ _)

theorem AxisPoles.period_zpow_fixes {a : G} (P : AxisPoles m a)
    (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ) (k : ℤ) {x : X} (atPole : x ∈ P.points) :
    boundaryAction m δ hyp (a ^ k) x = x := by
  let α := boundaryAction m δ hyp
  have step := P.period_fixes δ hyp atPole
  have natural (n : ℕ) : α (a ^ n) x = x := by
    induction n with
    | zero => rw [pow_zero, map_one]; rfl
    | succ n ih => rw [pow_succ, map_mul, Homeomorph.mul_apply, step, ih]
  cases k with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact natural n
  | negSucc n =>
    rw [zpow_negSucc, map_inv]
    change (α (a ^ (n + 1))).symm x = x
    exact (α (a ^ (n + 1))).symm_apply_eq.mpr (natural (n + 1)).symm

/-- An orbit that approaches the interior of a closed side forward
and avoids it backward has a first integer step into that side. -/
theorem AxisPoles.exists_first_power_mem_of_mem_interior {a : G} (P : AxisPoles m a)
    (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ)
    {S : Set X} (closedS : IsClosed S) (attract : P.positive ∈ interior S) (repel : P.negative ∉ S)
    {x : X} (outside : x ∉ P.points) :
    ∃ k : ℤ, boundaryAction m δ hyp (a ^ k) x ∈ S ∧
      boundaryAction m δ hyp (a ^ (k - 1)) x ∉ S := by
  let α := boundaryAction m δ hyp
  let _ : T2Space X := hausdorff_boundary m δ hyp
  have offPos : P.positive ∈ ({x} : Set X)ᶜ := fun h => outside
    ((mem_singleton_iff.mp h) ▸ (mem_insert P.positive ({P.negative} : Set X)))
  have offNeg : P.negative ∈ ({x} : Set X)ᶜ := fun h => outside
    ((mem_singleton_iff.mp h) ▸ (mem_insert_of_mem P.positive (mem_singleton P.negative)))
  have hit : x ∉ ({x} : Set X)ᶜ := by simp
  obtain ⟨N, forward⟩ := north_south m δ hyp P.positive P.negative
    (metricGroup_injective_zpowers P.live) P.along_metric P.against_metric
    (interior S) ({x} : Set X)ᶜ isOpen_interior attract isClosed_singleton.isOpen_compl offNeg
  have reverse : Function.Injective (fun k : ℤ => a⁻¹ ^ k) := by
    intro i j e
    exact P.live (by simpa only [inv_zpow, inv_inv] using congrArg (fun g : G => g⁻¹) e)
  have returnShadow : Shadows m (repr P.positive)
      (letI := Geometry.Electric.Combing.toGroup G; fun n : ℕ => (a⁻¹)⁻¹ ^ n) := by
    simpa only [inv_inv] using P.along_metric
  obtain ⟨M, backward⟩ := north_south m δ hyp P.negative P.positive
    (metricGroup_injective_zpowers reverse) P.against_metric returnShadow
    Sᶜ ({x} : Set X)ᶜ closedS.isOpen_compl repel isClosed_singleton.isOpen_compl offPos
  have finds : α (a ^ (N : ℤ)) x ∈ S := by
    have member := interior_subset (forward N le_rfl x hit)
    change α (letI := Geometry.Electric.Combing.toGroup G; a ^ N) x ∈ S at member
    rw [congrFun (metricGroup_npowers a) N] at member
    simpa only [zpow_natCast] using member
  have misses (n : ℕ) (large : M ≤ n) : α (a ^ (-(n : ℤ))) x ∉ S := by
    have missed := backward n large x hit
    change α (letI := Geometry.Electric.Combing.toGroup G; a⁻¹ ^ n) x ∈ Sᶜ at missed
    rw [congrFun (metricGroup_npowers a⁻¹) n] at missed
    simpa only [zpow_neg, zpow_natCast, inv_pow, mem_compl_iff] using missed
  have bounded : ∃ b : ℤ, ∀ k : ℤ, α (a ^ k) x ∈ S → b ≤ k := by
    refine ⟨-(M : ℤ), fun k hk => ?_⟩
    by_contra! small
    have missed := misses (-k).toNat (by omega)
    rw [show -((-k).toNat : ℤ) = k by omega] at missed
    exact missed hk
  obtain ⟨k, mem, least⟩ := Int.exists_least_of_bdd bounded ⟨(N : ℤ), finds⟩
  exact ⟨k, mem, fun previous => by have := least (k - 1) previous; omega⟩

/-- The deck translate of a positioned lift depends only on the
translating element modulo right powers of its period. -/
theorem LocallyShortestAxis.trace_translate_right_period {a : G} (A : LocallyShortestAxis v a)
    {p : CutEdge v a A.shore → EdgePosition} (positions : A.positions = p ∘ projectRegularCutEdge v a)
    (g : G) (k : ℤ) :
    v.mapTotalSheet (translateIdentity (g * a ^ k)⁻¹) ⁻¹' A.trace =
      v.mapTotalSheet (translateIdentity g⁻¹) ⁻¹' A.trace := by
  have stable : v.mapTotalSheet (translateIdentity (a ^ (-k))) ⁻¹' A.trace = A.trace := by
    change v.mapTotalSheet (translateIdentity (a ^ (-k))) ⁻¹' cutGeodesicTrace v 1 A.positions =
      cutGeodesicTrace v 1 A.positions
    rw [positions]
    exact cutGeodesicTrace_lift_period_preimage v p (-k)
  rw [mul_inv_rev, mapTotalSheet_deck_mul v, ← zpow_neg]
  change v.mapTotalSheet (translateIdentity g⁻¹) ⁻¹' (v.mapTotalSheet (translateIdentity (a ^ (-k))) ⁻¹' A.trace) =
    v.mapTotalSheet (translateIdentity g⁻¹) ⁻¹' A.trace
  rw [stable]

set_option maxHeartbeats 900000 in
/-- Replace a translating element by a power on the right of the
reference period. The second translate then has its positive pole on
the target side, with the preceding translate on the opposite side. -/
theorem exists_normalized_square_translate {a g : G}
    (A : LocallyShortestAxis v a) (B : LocallyShortestAxis v (MulAut.conj g a))
    (P : AxisPoles m a) (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ)
    (ambient : (D).Preconnected) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    {p : CutEdge v a A.shore → EdgePosition} (positions : A.positions = p ∘ projectRegularCutEdge v a)
    (traceB : B.trace = v.mapTotalSheet (translateIdentity g⁻¹) ⁻¹' A.trace)
    (moveAB : ∀ t : Bool, boundaryAction m δ hyp g '' A.idealSide m t = B.idealSide m t)
    (apart : Disjoint P.points (P.translatedBy δ hyp g).points) (s : Bool)
    (attract : (P.translatedBy δ hyp g).positive ∈ A.idealSide m s)
    (repel : (P.translatedBy δ hyp g).negative ∈ A.idealSide m (!s)) :
    ∃ k : ℤ,
      let b := MulAut.conj g a
      let h := g * a ^ k
      B.trace = v.mapTotalSheet (translateIdentity h⁻¹) ⁻¹' A.trace ∧
      (∀ t : Bool, boundaryAction m δ hyp h '' A.idealSide m t = B.idealSide m t) ∧
      (∀ x ∈ P.points, boundaryAction m δ hyp h x = boundaryAction m δ hyp g x) ∧
      boundaryAction m δ hyp (h ^ 2) P.positive ∈ A.idealSide m s ∧
      boundaryAction m δ hyp (b⁻¹ * h ^ 2) P.positive ∈ A.idealSide m (!s) := by
  let α := boundaryAction m δ hyp
  let b := MulAut.conj g a
  let Q := P.translatedBy δ hyp g
  let x := α g Q.positive
  have offQ : x ∉ Q.points := by
    change α g Q.positive ∉ Q.points
    rw [P.translatedBy_points]
    exact fun h => Set.disjoint_left.mp apart
      ((α g).injective.mem_set_image.mp h) (mem_insert _ _)
  have properties := A.idealSide_properties P ambient dim δ hyp s
  have posOff := Set.disjoint_left.mp apart.symm (show Q.positive ∈ Q.points from mem_insert _ _)
  have negOff := Set.disjoint_left.mp apart.symm (show Q.negative ∈ Q.points from
    mem_insert_of_mem _ (mem_singleton _))
  have attraction : Q.positive ∈ interior (A.idealSide m s) := by
    have atOpen : Q.positive ∈ (A.idealSide m (!s))ᶜ :=
      fun h => posOff (properties.2.2 ▸ (show Q.positive ∈ A.idealSide m s ∩ A.idealSide m (!s) from ⟨attract, h⟩))
    apply mem_interior_iff_mem_nhds.mpr
    refine mem_of_superset ((A.idealSide_properties P ambient dim δ hyp (!s)).1.isOpen_compl.mem_nhds atOpen) ?_
    intro y hy
    have one : y ∈ A.idealSide m s ∪ A.idealSide m (!s) := properties.2.1.symm ▸ mem_univ y
    exact one.resolve_right hy
  obtain ⟨k, enter, previous⟩ := Q.exists_first_power_mem_of_mem_interior δ hyp properties.1
    attraction (fun h => negOff (properties.2.2 ▸
      (show Q.negative ∈ A.idealSide m s ∩ A.idealSide m (!s) from ⟨h, repel⟩))) offQ
  let h := g * a ^ k
  have left : h = b ^ k * g := by
    change g * a ^ k = (MulAut.conj g a) ^ k * g
    rw [← map_zpow]
    change g * a ^ k = (g * a ^ k * g⁻¹) * g
    group
  have same : ∀ y ∈ P.points, α h y = α g y := by
    intro y hy
    rw [show h = g * a ^ k from rfl, map_mul, Homeomorph.mul_apply, P.period_zpow_fixes δ hyp k hy]
  have pos : α (h ^ 2) P.positive = α (b ^ k) x := by
    rw [pow_two, map_mul, Homeomorph.mul_apply, same _ (mem_insert _ _)]
    change α h Q.positive = α (b ^ k) x
    rw [left, map_mul, Homeomorph.mul_apply]
  have before : α (b⁻¹ * h ^ 2) P.positive = α (b ^ (k - 1)) x := by
    rw [map_mul, Homeomorph.mul_apply, pos, ← Homeomorph.mul_apply, ← map_mul,
      ← zpow_neg_one, ← zpow_add, show -1 + k = k - 1 by omega]
  refine ⟨k, ?_, ?_, same, pos.symm ▸ enter, ?_⟩
  · exact traceB.trans (A.trace_translate_right_period positions g k).symm
  · intro t
    calc
      α (g * a ^ k) '' A.idealSide m t = α g '' (α (a ^ k) '' A.idealSide m t) := by
        rw [map_mul, Set.image_image]
        rfl
      _ = B.idealSide m t := by
        rw [regular_period_preserves_ideal_side v m δ hyp dim a A.positions k t, moveAB]
  · have sides : α (b ^ (k - 1)) x ∈ A.idealSide m s ∪ A.idealSide m (!s) :=
      properties.2.1.symm ▸ mem_univ _
    exact before.symm ▸ sides.resolve_left previous

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.AxisPoles.nonempty_of_injective_zpow
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.AxisPoles.nonempty_of_disjoint_translate
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.AxisPoles.period_zpow_fixes
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.AxisPoles.exists_first_power_mem_of_mem_interior
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestAxis.trace_translate_right_period
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.exists_normalized_square_translate

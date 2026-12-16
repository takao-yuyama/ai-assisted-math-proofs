import WellNestedWordProblem.MalnormalSpecialQuotients.CoreCollarExactIntersections
import WellNestedWordProblem.MalnormalSpecialQuotients.CoreCollarHull
import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteCoreCollarTransports
import WellNestedWordProblem.MalnormalSpecialQuotients.SaturatedCoreSeparation
import WellNestedWordProblem.MalnormalSpecialQuotients.RelativeOrbitBanks
import WellNestedWordProblem.MalnormalSpecialQuotients.BasedOrbitEmbedding
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleProductSeparation

/-! Sufficiently deep finite normal boundary kernels can be
prescribed simultaneously for a finite quotient of a vertex core.
The quotient retains the chosen boundary orbits and separates
any specified finite list of elements outside the core. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.CoreCollarWord

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore
open WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G I V T F : Type} [GroupLaw G] [MulAction G V] [Finite I] [Finite F]
variable {D : Distance V} {ev : T → G}

set_option maxHeartbeats 950000 in
theorem deep_boundary_kernels_give_exact_finite_core_cover
    (m : Marking ev) (δ : ℕ) (wordHyp : Rips.FourPoint (wordDistance m) δ)
    (wordGeo : Geodesic (wordDistance m))
    (wordLeft : ∀ g x y : G, (wordDistance m).d (g*x) (g*y) = (wordDistance m).d x y)
    (wordLocallyFinite : {(g : G) | (wordDistance m).d 1 g ≤ 1}.Finite)
    (separability : QuasiconvexSubgroupSeparability m)
    (H : Subgroup G) (hSep : SubsetSeparable (H : Set G))
    (B : Set V) (base : V) (atBase : base ∈ B) (A : I → Set V)
    (stable : H ≤ MulAction.stabilizer G B)
    (bank : HasOrbitBank H B)
    (pBank : ∀ i, HasOrbitBank (MulAction.stabilizer G (A i)) (A i))
    (distinct : ∀ i j (h : H), h.val • A i = A j → i = j)
    (geo : Geodesic D) (iso : ∀ (g : G) x y, D.d (g • x) (g • y) = D.d x y)
    (proper : ∀ x r, {g : G | D.d x (g • x) ≤ r}.Finite)
    (cvB : Convex D B) (cvA : ∀ i, Convex D (A i)) (meets : ∀ i, (B ∩ A i).Nonempty)
    (C M : ℕ) (hyp : Rips.FourPoint D C) (wideM : 8*C ≤ M)
    (overlapSmall : ∀ (g h : G) i j, g • A i ≠ h • A j → OverlapBound D (g • A i) (h • A j) (4*C) M)
    (overlapLarge : ∀ (g h : G) i j, g • A i ≠ h • A j → OverlapBound D (g • A i) (h • A j) (8*C) M)
    (root : F → G) (outside : ∀ k, root k ∉ H) :
    ∃ N : FiniteIndexNormalSubgroup G,
      ∀ K : ∀ i, FiniteIndexNormalSubgroup (MulAction.stabilizer G (A i)),
        (∀ i, (K i).toSubgroup ≤ N.toSubgroup.comap (MulAction.stabilizer G (A i)).subtype) →
        ∃ U : Subgroup G, U.FiniteIndex ∧ H ≤ U ∧
          (∀ k, root k ∉ U) ∧
          (∀ i, U.comap (MulAction.stabilizer G (A i)).subtype =
            H.comap (MulAction.stabilizer G (A i)).subtype ⊔ (K i).toSubgroup) ∧
          ∀ i j (g : G), g ∈ U → g • A i = A j → i = j := by
  let P (i : I) := MulAction.stabilizer G (A i)
  let M₀ := 2*allowance C 0 M + max M (3*C)
  obtain ⟨W, _, avoids⟩ := separate_finite_family
    (FiniteIndexNormalSubgroup.ofSubgroup (⊤ : Subgroup G))
    (fun _ : F => (H : Set G)) root (fun k => hSep _ (outside k))
  obtain ⟨N, below, protects⟩ := saturated_subgroup_eliminates_short_moves D iso proper H B bank hSep M₀ W
  refine ⟨N, fun K depth => ?_⟩
  let S (i : I) := H.comap (P i).subtype ⊔ (K i).toSubgroup
  let R (i : I) := (S i).map (P i).subtype
  let J := coreCollarJoin H R
  have coreIn : H ≤ J := core_le_join
  have boundaryIn (i : I) : R i ≤ J := boundary_le_join i
  have boundary (i : I) : R i ≤ P i := by
    rintro _ ⟨p, _, rfl⟩
    exact p.property
  have traceR (i : I) : (R i).comap (P i).subtype = S i :=
    Subgroup.comap_map_eq_self_of_injective (P i).subtype_injective _
  have contains (i : I) : H ⊓ P i ≤ R i := fun x hx =>
    ⟨⟨x, hx.2⟩, (le_sup_left : H.comap (P i).subtype ≤ S i) (show (⟨x, hx.2⟩ : P i) ∈ H.comap (P i).subtype from hx.1), rfl⟩
  have relativeS (i : I) : (S i).FiniteIndex :=
    Subgroup.finiteIndex_of_le (H := (K i).toSubgroup) le_sup_right
  let _ (i : I) : (S i).FiniteIndex := relativeS i
  have inSaturation (i : I) : R i ≤ saturation H N := by
    have bound : S i ≤ (saturation H N).comap (P i).subtype := by
      apply sup_le
      · exact fun _ hx => subgroup_le_saturation H N hx
      · exact fun _ hx => quotient_kernel_le_saturation H N (depth i hx)
    exact Subgroup.map_le_iff_le_comap.mpr bound
  have enlargedLe : J ≤ saturation H N := by
    apply (Subgroup.closure_le _).mpr
    rintro x (hx | hx)
    · exact subgroup_le_saturation H N hx
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      exact inSaturation i hi
  have far (i : I) (r : R i) (out : r.val ∉ H) (x : V) (hx : x ∈ B) (y : V) (hy : y ∈ B) :
      M₀ < D.d x (r.val • y) :=
    lt_of_not_ge (fun le => out (protects r.val (inSaturation i r.property) x hx y hy le))
  have enlargedTransport := enlarged_core_preserves_boundary_transports B A stable boundary contains distinct
    geo iso cvB cvA meets C M hyp wideM far overlapSmall overlapLarge
  have hull := carrier_hull_is_quasiconvex B A stable boundary contains distinct geo iso cvB cvA meets
    C M hyp far overlapSmall
  have inHull : base ∈ carrierHull B A J := ⟨1, base, Or.inl atBase, one_smul ..⟩
  have hullBank := carrier_hull_has_finite_orbit_bank B A bank
    (fun i => restrict_orbit_bank_relative (P i) (S i) (pBank i))
  obtain ⟨L, lip⟩ := orbit_lipschitz_of_finite_unit_ball base wordGeo iso wordLeft wordLocallyFinite
  obtain ⟨q, qc⟩ := quasiconvex_cocompact_carrier_group_quasiconvex δ wordHyp geo
    (carrierHull B A J) (25*C) hull base inHull J (carrier_hull_stays B A J) hullBank iso wordLeft
    (proper base) L lip
  have sep := separate_subgroup_as_set J (separability J q qc)
  have outJ (k : F) : root k ∉ J := by
    intro hg
    obtain ⟨x, hx, read⟩ := saturation_same_class (enlargedLe hg)
    exact ((avoids k).refine below).avoid_matching_product hx read
  let _ (i : I) : ((R i).comap (P i).subtype).FiniteIndex := (traceR i).symm ▸ relativeS i
  obtain ⟨N', _, separateRoot, exactTrans⟩ := finite_saturation_keeps_exact_core_collar_transports
    A R J sep boundaryIn enlargedTransport N root outJ
  let U := saturation J N'
  have HU : H ≤ U := coreIn.trans (subgroup_le_saturation J N')
  refine ⟨U, inferInstance, HU, separateRoot, ?_, fun i j g hg same => (exactTrans i j g hg same).1⟩
  intro i
  change U.comap (P i).subtype = S i
  rw [←traceR i]
  ext p
  constructor
  · intro hp
    exact (exactTrans i i p.val hp p.property).2
  · intro hp
    exact subgroup_le_saturation J N' (boundaryIn i hp)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.CoreCollarWord

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.CoreCollarWord.deep_boundary_kernels_give_exact_finite_core_cover

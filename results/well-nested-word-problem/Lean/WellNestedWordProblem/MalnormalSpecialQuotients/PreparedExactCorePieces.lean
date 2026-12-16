import WellNestedWordProblem.MalnormalSpecialQuotients.DeepExactCoreCovers
import WellNestedWordProblem.MalnormalSpecialQuotients.CoreNormalEdgeReads
import WellNestedWordProblem.MalnormalSpecialQuotients.PreferredBoundaryOrbitRepresentatives
import WellNestedWordProblem.CubicalGeometry.FilledWordMarking

/-! Apply the exact core cover to a single visible coset piece.
Boundary-coset fibres then recover the orbit of the chosen
normal kernel on each boundary. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {A L V J Z I F : Type} [GroupLaw A] [MulAction A V] [MulAction A J] [MulAction A Z]
variable [Finite I] [Finite F] {ev : L → A} {D : Distance V}

set_option maxHeartbeats 1000000 in
theorem exact_core_piece_has_finite_local_coset_read
    (m : Marking ev) (δ : ℕ) (wordHyp : Rips.FourPoint (wordDistance m) δ)
    (separability : QuasiconvexSubgroupSeparability m)
    (z : Z) (sepZ : SubsetSeparable (MulAction.stabilizer A z : Set A))
    (B : Set V) (base : V) (atBase : base∈B)
    (stable : MulAction.stabilizer A z ≤ MulAction.stabilizer A B)
    (bank : HasOrbitBank (MulAction.stabilizer A z) B)
    (r : I→J) (carrier : J→Set V)
    (natural : ∀ (g : A) d, carrier (g • d)=g • carrier d) (injective : Function.Injective carrier)
    (pBank : ∀ i, HasOrbitBank (MulAction.stabilizer A (carrier (r i))) (carrier (r i)))
    (distinct : ∀ i j (h : MulAction.stabilizer A z), h.val • r i=r j → i=j)
    (geo : Geodesic D) (iso : ∀ (g : A) x y, D.d (g • x) (g • y)=D.d x y)
    (proper : ∀ x n, {g : A | D.d x (g • x) ≤ n}.Finite)
    (cvB : Convex D B) (cvA : ∀ i, Convex D (carrier (r i))) (meets : ∀ i, (B ∩ carrier (r i)).Nonempty)
    (C M : ℕ) (hyp : Rips.FourPoint D C) (wide : 8*C≤M)
    (smallOver : ∀ (g h : A) i j, g • carrier (r i) ≠ h • carrier (r j) →
      OverlapBound D (g • carrier (r i)) (h • carrier (r j)) (4*C) M)
    (largeOver : ∀ (g h : A) i j, g • carrier (r i) ≠ h • carrier (r j) →
      OverlapBound D (g • carrier (r i)) (h • carrier (r j)) (8*C) M)
    (bad : F→A) (outside : ∀ k, bad k∉MulAction.stabilizer A z)
    (visible : J→Z→Prop)
    (select : ∀ (d : J) (a : A), visible d (a • z) →
      ∃ (i : I) (h : MulAction.stabilizer A z), h.val • r i=a⁻¹ • d) :
    ∃ depth : FiniteIndexNormalSubgroup A,
      ∀ N : FiniteIndexNormalSubgroup A, N.toSubgroup≤depth.toSubgroup →
      ∃ L : Subgroup A, L.FiniteIndex ∧ MulAction.stabilizer A z≤L ∧ (∀ t, bad t∉L) ∧
        ∀ (d : J) (a b : A), visible d (a • z) → visible d (b • z) →
          ((QuotientGroup.mk a : A⧸L)=QuotientGroup.mk b ↔
            ∃ k : A, k∈N.toSubgroup ∧ k • d=d ∧ k • (a • z)=b • z) := by
  let H := MulAction.stabilizer A z
  let Ap (i : I) := carrier (r i)
  have distinct' (i j : I) (h : H) (same : h.val • Ap i = Ap j) : i=j :=
    distinct i j h (injective ((natural h.val (r i)).trans same))
  obtain ⟨depth,build⟩ := WellNestedWordProblem.MalnormalSpecialQuotients.CoreCollarWord.deep_boundary_kernels_give_exact_finite_core_cover m δ wordHyp
    (OrdinaryHyperbolicity.geodesic m) (MullerSchupp.CenterGeometry.dist_translate m.norm) (marked_unit_ball_finite m)
    separability H sepZ B base atBase Ap stable bank pBank distinct' geo iso proper cvB cvA meets
    C M hyp wide smallOver largeOver bad outside
  refine ⟨depth,fun N below=>?_⟩
  let K (i : I) := N.comap (MulAction.stabilizer A (Ap i)).subtype
  obtain ⟨L,idx,hL,avoids,trace,exact_⟩ := build K (fun _ _ hx=>below hx)
  have conjugate (i : I) : MulAction.stabilizer A (Ap i)=MulAction.stabilizer A (r i) :=
    subgroup_carrier_stabilizer_of_equivariant_injective carrier natural injective (r i)
  have reads (i : I) :
      let S := MulAction.stabilizer A (r i)
      L.comap S.subtype=H.comap S.subtype ⊔ N.toSubgroup.comap S.subtype := by
    dsimp only
    rw [←conjugate i]
    exact trace i
  have rigid (i j : I) (g : A) (hg : g∈L) (eq : g • r i=r j) : i=j :=
    exact_ i j g hg ((natural g (r i)).symm.trans (congrArg carrier eq))
  refine ⟨L,idx,hL,avoids,fun d a b x y=>?_⟩
  let _ := N.isNormal'
  exact exact_core_coset_observation_sees_normal_orbits z N.toSubgroup L r hL rigid reads d a b
    (select d a x) (select d b y)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling.exact_core_piece_has_finite_local_coset_read

import WNGeometryRationalDirectionStabilizer
import WNGeometryLimitComplementCompact
import WNGeometryFiberLimitSets

/-! A punctured rational cut quotient cannot have a compact
fundamental set for the stabilizer of a nondegenerate fibre. Finite
direction stabilizers force this, whereas quasiconvexity would
supply such a set. -/
namespace WellNestedWordProblem.Geometry.RayBoundary

open Set Topology

theorem no_compact_domain_of_finite_direction_stabilizer {G Z : Type}
    [Group G] [TopologicalSpace Z] [T2Space Z] [ConnectedSpace Z] [LocallyConnectedSpace Z]
    (α : G →* Z ≃ₜ Z) (H : Subgroup G) {z w : Z} (wz : w ≠ z)
    (fix : ∀ g ∈ H, α g z = z)
    (finite : {g : G | g ∈ H ∧ α g '' punctureSide w z = punctureSide w z}.Finite) :
    ¬ ∃ K : Set Z, IsCompact K ∧ K ⊆ ({z} : Set Z)ᶜ ∧
      ∀ x ≠ z, ∃ g ∈ H, α g x ∈ K := by
  classical
  rintro ⟨K,compact,within,coverOrbit⟩
  let D := {x : Z // x ≠ z}
  let U (i : D) := punctureSide i.val z
  have opened (i : D) : IsOpen (U i) := isClosed_singleton.isOpen_compl.connectedComponentIn
  have all : K ⊆ ⋃ i, U i := by
    intro x xK
    have ne : x ≠ z := within xK
    exact mem_iUnion.mpr ⟨⟨x,ne⟩,mem_connectedComponentIn ne⟩
  obtain ⟨I, cover⟩ := compact.elim_finite_subcover U opened all
  let C := punctureSide w z
  let S (i : D) : Set G := {g | g ∈ H ∧ α g '' C = U i}
  have finiteS (i : D) : (S i).Finite := by
    by_cases nonempty : (S i).Nonempty
    · obtain ⟨h, hH, hC⟩ := nonempty
      apply (finite.image (h*·)).subset
      rintro g ⟨gH,gC⟩
      have pair : α (h⁻¹*g) '' C = C := by
        calc
          α (h⁻¹*g) '' C = (α h).symm '' (α g '' C) := by
            rw [← Set.image_comp, map_mul, map_inv]
            rfl
          _ = C := by rw [gC, ← hC]; exact (α h).toEquiv.symm_image_image C
      exact ⟨h⁻¹*g,⟨H.mul_mem (H.inv_mem hH) gH,pair⟩,mul_inv_cancel_left h g⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp nonempty]
      exact finite_empty
  let A := ⋃ i ∈ I, S i
  have finiteA : A.Finite := I.finite_toSet.biUnion (fun i _ => finiteS i)
  let L := ⋃ g ∈ A, (α g) ⁻¹' K
  have closedL : IsClosed L :=
    finiteA.isClosed_biUnion (fun g _ => compact.isClosed.preimage (α g).continuous)
  have sub : C ⊆ L := by
    intro x xC
    have xz : x ≠ z := connectedComponentIn_subset _ _ xC
    obtain ⟨g,gH,gx⟩ := coverOrbit x xz
    obtain ⟨i,iI,gi⟩ := mem_iUnion₂.mp (cover gx)
    have shifted : α g '' C = punctureSide (α g w) z := by
      change α g '' connectedComponentIn ({z} : Set Z)ᶜ w = _
      rw [(α g).image_connectedComponentIn wz, (α g).image_compl, image_singleton, fix g gH]
      rfl
    have xIn : α g x ∈ punctureSide (α g w) z := shifted ▸ mem_image_of_mem _ xC
    have sideW : punctureSide (α g w) z = punctureSide (α g x) z := connectedComponentIn_eq xIn
    have sideI : U i = punctureSide (α g x) z := connectedComponentIn_eq gi
    have same : punctureSide (α g w) z = U i := sideW.trans sideI.symm
    have gA : g ∈ A := mem_iUnion₂.mpr ⟨i,iI,⟨gH,shifted.trans same⟩⟩
    exact mem_iUnion₂.mpr ⟨g,gA,gx⟩
  have near : z ∈ closure C := by rw [puncture_side_closure w z wz]; exact mem_insert _ _
  obtain ⟨g, hg, gz⟩ := mem_iUnion₂.mp (closure_minimal sub closedL near)
  obtain ⟨i, iI, gH, gC⟩ := mem_iUnion₂.mp hg
  have hit : α g z ∈ K := gz
  exact (within hit) (fix g gH)

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.Relative WellNestedWordProblem.Geometry.Electric WellNestedWordProblem.Geometry.Itineraries WellNestedWordProblem.Geometry.Layers WellNestedWordProblem.Geometry.ElectricAdmissible
attribute [local instance] Electric.Combing.toGroup

variable {G T J I : Type} [GroupLaw G] {ev : T → G} {A : Axes G J I}
variable (m : Marking ev) (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
local notation "Y" => Boundary (wordDistance m) (1 : G)
local notation "β" => boundaryAction m C hyp

theorem rational_fiber_not_fg_of_nontrivial_quotient [ConnectedSpace Y] [Nontrivial (RationalQuot Y)]
    (P : Presentation A) (sound : SoundReps A P) (big : Powers.BigPowers A.gen)
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | MullerSchupp.GrammarDifferences.read ev w = 1})
    {a b k K : ℕ} (law : MarkedPolygonLaw (MullerSchupp.Layers.Edge ev) (metric m P) a b k K)
    (z : RationalQuot Y) (connected : IsConnected (rationalProjection ⁻¹' {z}))
    (large : (rationalProjection ⁻¹' {z}).Nontrivial) :
    ¬ (fiberStabilizer (rationalAction β) z).FG := by
  intro fg
  let _ : CompactSpace Y := compact_boundary m C hyp
  let _ : T2Space Y := hausdorff_boundary m C hyp
  let Z := RationalQuot Y
  let _ : T2Space Z := rational_quotient_hausdorff
  let _ : LocallyConnectedSpace Z := rational_quotient_locally_connected
  let q := @rationalProjection Y _ _
  let α := rationalAction β
  have cont : Continuous q := continuous_quotient_mk'
  have equiv (g : G) (x : Y) : q (β g x) = α g (q x) := rfl
  let H := fiberStabilizer α z
  obtain ⟨w,wz⟩ := exists_ne z
  let S : Subgroup G := H ⊓ boundaryStab α (punctureSide w z)
  let _ : Finite S := finite_periodic_subgroup m C hyp wp S
    (fun g hg => rational_direction_torsion m C hyp wp z w wz large hg.1
      (hg.2 ▸ mem_image_of_mem (α g) (mem_connectedComponentIn wz)))
  have finite : {g : G | g ∈ H ∧ α g '' punctureSide w z = punctureSide w z}.Finite :=
    Set.toFinite (S : Set G)
  have lim := connected_fiber_limit_of_fg m C hyp P sound big wp law α q cont equiv z connected large fg
  obtain ⟨Q,qc⟩ := WellNestedWordProblem.Classification.locally_quasiconvex m wp H fg
  obtain ⟨D,compact,away,cover⟩ := compact_domain_outside_quasiconvex_limit m C hyp H Q qc
  apply no_compact_domain_of_finite_direction_stabilizer α H wz (fun _ hg => hg) finite
  refine ⟨q '' D,compact.image cont,?_,?_⟩
  · rintro _ ⟨x,xD,rfl⟩ hx
    exact away xD (lim.symm ▸ hx)
  · intro v vz
    obtain ⟨x,rfl⟩ := Quotient.mk_surjective v
    have out : x ∉ limitSet m H := by
      intro inside
      have mem : x ∈ q ⁻¹' {z} := lim ▸ inside
      exact vz (show q x = z from mem)
    obtain ⟨g,gH,gx⟩ := cover x out
    exact ⟨g,gH,⟨β g x,gx,equiv g x⟩⟩

#print axioms no_compact_domain_of_finite_direction_stabilizer
#print axioms rational_fiber_not_fg_of_nontrivial_quotient

end WellNestedWordProblem.Geometry.RayBoundary

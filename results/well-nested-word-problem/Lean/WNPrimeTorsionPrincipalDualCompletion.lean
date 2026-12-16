import WellNestedWordProblem.MalnormalSpecialQuotients.MarkedNativeHalfCharts
import WellNestedWordProblem.MalnormalSpecialQuotients.PrincipalCofinalVertexKernels
import WellNestedWordProblem.MalnormalSpecialQuotients.ActualPrincipalCoreTables
import WellNestedWordProblem.MalnormalSpecialQuotients.IntrinsicInfiniteEdgeInput
import WellNestedWordProblem.MalnormalSpecialQuotients.PrincipalDualMetric

set_option autoImplicit false

/-! Combine the two local constructions on the proper
principal dual. The resulting virtual special model is
the remaining infinite-edge input to prime torsion separation. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open SimpleGraph WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.Walls.CubicalCenter
open WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.MalnormalSpecialQuotients.Hull WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
attribute [local instance] WNPlane.projectInstance Electric.Combing.toGroup
noncomputable section

set_option maxHeartbeats 3300000 in
theorem intrinsic_infinite_proper_edge_combination : IntrinsicInfiniteProperEdgeCombination := by
  intro G V T group ev
  let law : GroupLaw G := @WNPlane.projectLaw G group
  let _ := law
  let engine := @Electric.Combing.toGroup G law
  have groupAgreement : engine=group := Group.ext rfl
  let statement (groupStructure : Group G) : Prop :=
    letI := groupStructure
    ∀ (m : Marking ev) (C : ℕ), Rips.FourPoint (wordDistance m) C →
      ∀ (X : SimpleGraph V) [MulAction G V], X.IsTree → WNPlane.TreeAction.Preserves G X →
      WithoutInversions G X → Cocompact (A:=G) X →
      ∀ {u v : V}, X.Adj u v → (∀ x y, X.Adj x y → Cross G u v x y) →
        Infinite (edgeGroup G u v) → edgeGroup G u v ≠ MulAction.stabilizer G u →
        edgeGroup G u v ≠ MulAction.stabilizer G v →
        (∀ x y, X.Adj x y →
          (∃ R, SetConvex (wordDistance m) (edgeGroup G x y : Set G) R) ∧
          ∀ g : G, Infinite (edgeGroup G x y ⊓
            (edgeGroup G x y).map (MulAut.conj g).toMonoidHom : Subgroup G) → g∈edgeGroup G x y) →
        (∀ v : V, VirtualFiniteSpecialModel (MulAction.stabilizer G v)) → VirtualFiniteSpecialModel G
  change statement group
  apply Eq.mp (congrArg statement groupAgreement)
  let _ : Group G := engine
  intro m C hyper X action tree moves safe _ u v edge one infinite _ proper constraints models
  let _ : Fact (WNPlane.TreeAction.Preserves G X) := ⟨moves⟩
  let d : X.Dart := ⟨(u,v),edge⟩
  have qc (a b : V) (e : X.Adj a b) : ∃ R,IsQuasiconvex m (edgeGroup G a b) R := (constraints a b e).1
  have apart (a : X.Dart) (g : G) :
      Infinite (edgeGroup G a.fst a.snd ⊓ (edgeGroup G a.fst a.snd).map (MulAut.conj g).toMonoidHom : Subgroup G) →
      g∈edgeGroup G a.fst a.snd := (constraints a.fst a.snd a.adj).2 g
  have cross (a b : X.Dart) : Cross G a.fst a.snd b.fst b.snd :=
    cross_from_common_edge u v (one _ _ a.adj) (one _ _ b.adj)
  let _ : Finite (Orbit G V) := vertex_orbits_finite_of_one_edge_orbit tree edge one
  let mark (i : Orbit G V) := Classical.choice (marked_vertex_orbits_of_quasiconvex_edges tree moves safe m C hyper qc i)
  obtain ⟨Q,edgeNear⟩ := qc u v edge
  obtain ⟨edgeWalls⟩ := marked_orbit_incidence_has_common_proper_bank m C hyper mark Q edgeNear (fun i=>models i.out)
  have projectedModel (i : Orbit G V) :
      @VirtualFiniteSpecialModel (MulAction.stabilizer G i.out)
        (@Electric.Combing.toGroup (MulAction.stabilizer G i.out)
          (@WNPlane.projectLaw _ (MulAction.stabilizer G i.out).toGroup)) := by
    let A := MulAction.stabilizer G i.out
    let law := @WNPlane.projectLaw A A.toGroup
    have groupEq : @Electric.Combing.toGroup A law=A.toGroup := Group.ext rfl
    exact groupEq.symm ▸ models i.out
  let H := edgeGroup G u v
  let edgeEngine := @Electric.Combing.toGroup H (@WNPlane.projectLaw H H.toGroup)
  let _ : @MulAction H (CosetWall edgeWalls.group) edgeEngine.toMonoid :=
    @cosetWallAction H edgeWalls.Index edgeEngine edgeWalls.group
  have port (i : Orbit G V) :=
    marked_vertex_ports_of_one_edge mark u v edgeWalls i moves safe edge one qc
      (fun x y e g=> (constraints x y e).2 g) (projectedModel i)
  let B (i : Orbit G V) := Classical.choice (port i)
  have edgeApart (g : G) (hg : g∉edgeGroup G u v) :
      Finite (edgeGroup G u v ⊓ (edgeGroup G u v).map (MulAut.conj g).toMonoidHom : Subgroup G) :=
    not_infinite_iff_finite.mp (fun big=>hg ((constraints u v edge).2 g big))
  obtain ⟨seeds,disc,⟨family⟩,small,included⟩ :=
    Subdivision.original_tree_has_proper_principal_dual tree u m C hyper mark d edgeWalls safe B Q edgeNear one edgeApart
  let project (g : G) := g • u
  have projectMoves (g h : G) : project (g*h)=g • project h := mul_smul g h u
  have distinct : Function.Injective (transverseTrace (X:=X) project) :=
    Subdivision.original_transverse_traces_distinct tree moves edge one infinite proper ((constraints u v edge).2)
  have stabs := finite_principal_vertex_stabilizers_of_good_cells disc small
  have sides := original_transverse_traces_nonempty tree moves edge one infinite proper ((constraints u v edge).2)
  have banks (a : X.Dart) : (transverseDualBank project tree distinct included a).Nonempty :=
    transverse_boundary_bank_nonempty tree project distinct included disc a (sides a) (sides a.symm)
  have large (a : X.Dart) : Infinite (edgeGroup G a.fst a.snd) := by
    let _ := infinite
    obtain ⟨g,⟨p,q⟩|⟨p,q⟩⟩ := one a.fst a.snd a.adj
    · have eq : edgeGroup G a.fst a.snd =
        (edgeGroup G u v).map (MulAut.conj g).toMonoidHom := by rw [←p,←q,edge_group_translate]
      rw [eq]
      exact Infinite.of_injective _ ((edgeGroup G u v).equivMapOfInjective _ (MulAut.conj g).injective).injective
    · have eq : edgeGroup G a.fst a.snd =
        (edgeGroup G u v).map (MulAut.conj g).toMonoidHom := by
          rw [←p,←q,edge_group_translate,show edgeGroup G v u=edgeGroup G u v from inf_comm ..]
      rw [eq]
      exact Infinite.of_injective _ ((edgeGroup G u v).equivMapOfInjective _ (MulAut.conj g).injective).injective
  have bankInj := transverse_boundary_banks_injective tree moves project projectMoves distinct included disc family stabs
    cross apart large banks
  obtain ⟨B₀,metricHyp⟩ := principal_metric_four_point_of_cocompactness m C hyper disc family stabs
  have vertexNear (i : Orbit G V) : ∃ R,IsQuasiconvex m (MulAction.stabilizer G i.out) R := by
    let K := MulAction.stabilizer G i.out
    have full : SetConvex (wordDistance (mark i).marking) (Set.univ : Set K) 0 := by
      intro a _ _ j _
      exact ⟨a.v j,Set.mem_univ _,((wordDistance (mark i).marking).refl _).le⟩
    have actual := (mark i).quasiconvex_transfer (Set.univ : Set K) |>.mp ⟨0,full⟩
    rw [Set.image_univ,show Set.range K.subtype=(K : Set G) from congrArg SetLike.coe (Subgroup.range_subtype K)] at actual
    exact actual
  have sep (i : Orbit G V) : QuasiconvexSubgroupSeparability (mark i).marking := by
    let K := MulAction.stabilizer G i.out
    let law : GroupLaw K := WNPlane.projectLaw K
    let _ := law
    have groupEq : @Electric.Combing.toGroup K law=K.toGroup := Group.ext rfl
    exact quasiconvex_subgroups_separable_in_virtual_special_model (mark i).marking (mark i).δ
      (mark i).hyperbolic (groupEq.symm ▸ models i.out)
  have sync := cofinal_compatible_vertex_kernels_from_principal_boundaries tree moves project projectMoves distinct included
    disc family stabs d m C hyper mark qc (fun i=>models i.out) sep B₀ metricHyp safe banks bankInj one cross apart
  apply virtual_special_from_principal_dual_and_core_tables m C hyper disc family stabs tree moves safe edge one sync
    (fun i=>models i.out)
  intro H R near U g outside atA _ atG keeps _ bankV bankE
  obtain ⟨I,fin,r,read⟩ := bankV
  let F := {i : I // r i∈U}
  let _ := fin
  have vBank : HasOrbitBank H U := by
    refine ⟨F,inferInstance,(fun j=>r j.val),Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨j,h,rfl⟩
      exact (keeps h _).mpr j.property
    · intro x hx
      obtain ⟨i,h,atX⟩ := read x hx
      have has : r i∈U := (keeps h _).mp (atX.symm ▸ hx)
      exact ⟨⟨i,has⟩,h,atX⟩
  obtain ⟨J,finite,at',all⟩ := bankE
  let _ := finite
  exact local_core_table_of_principal_boundary_rows tree moves project projectMoves distinct included disc family stabs
    m C hyper mark d one safe sync vertexNear sep B₀ metricHyp banks bankInj cross apart
    H U R near keeps vBank at' all g outside atA atG

end
end WellNestedWordProblem.MalnormalSpecialQuotients

namespace WellNestedWordProblem.Classification

open MullerSchupp.CenterGeometry (Marking)
open WNPlane
attribute [local instance] WNPlane.projectInstance

theorem prime_torsion_separation_of_well_nested_word_problem
    {G T : Type} [Group G] {ev : T→G} (m : Marking ev) (wp : HasWellNestedWordProblem G) :
    PrimeTorsionSeparation m :=
  prime_torsion_of_infinite_proper_edge_combination
    (WellNestedWordProblem.MalnormalSpecialQuotients.infinite_proper_edge_combination_of_intrinsic_geometry WellNestedWordProblem.MalnormalSpecialQuotients.intrinsic_infinite_proper_edge_combination) m wp

/-- One finite quotient detects every nonidentity element of finite order. -/
theorem finite_quotient_detects_torsion_of_well_nested_word_problem
    {G : Type} [Group G] (wp : HasWellNestedWordProblem G) :
    ∃ N : FiniteIndexNormalSubgroup G, ∀ x : G, IsOfFinOrder x →
      QuotientGroup.mk' N.toSubgroup x=1 → x=1 := by
  have ⟨_,_,⟨monoidMarking⟩,_⟩ := wp
  let m := TreeAdjoiningLanguages.MonoidWordMarking.symmetrize monoidMarking
  obtain ⟨K,normal,index,free⟩ := torsionfree_index_of_prime_torsion_separation m
    (prime_torsion_separation_of_well_nested_word_problem m wp) wp
  let _ := normal
  let _ := index
  exact ⟨FiniteIndexNormalSubgroup.ofSubgroup K,fun x hx kill=>
    free x ((QuotientGroup.eq_one_iff x).mp kill) hx⟩

theorem classification_of_hierarchy_and_boundary
    {G T : Type} [Group G] [Group.FG G] {ev : T→G}
    (m : Marking ev) (accessibility : FiniteCyclicHierarchy.Existence)
    (surfaces : WellNestedWordProblem.RelativeSurfaceMaps.Relative.Existence)
    (noCut : OneEndedBoundaryHasNoGlobalCutPoints) :
    HasWellNestedWordProblem G ↔ ∃ H : Subgroup G,H.FiniteIndex ∧ IsFreeGroup H := by
  refine ⟨fun wp=>?_,hasWellNestedWordProblem_of_exists_finiteIndex_and_isFreeGroup⟩
  exact (classification_of_prime_torsion_separation_hierarchy_and_boundary m
    (prime_torsion_separation_of_well_nested_word_problem m wp) accessibility surfaces noCut).mp wp

end WellNestedWordProblem.Classification

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.intrinsic_infinite_proper_edge_combination
#print axioms WellNestedWordProblem.Classification.prime_torsion_separation_of_well_nested_word_problem
#print axioms WellNestedWordProblem.Classification.finite_quotient_detects_torsion_of_well_nested_word_problem
#print axioms WellNestedWordProblem.Classification.classification_of_hierarchy_and_boundary

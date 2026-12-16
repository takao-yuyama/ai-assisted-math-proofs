import WellNestedWordProblem.MalnormalSpecialQuotients.AssembledCoreSheetSeparation
import WellNestedWordProblem.MalnormalSpecialQuotients.GeneratedSubgroupCore
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleProductSeparation
import WellNestedWordProblem.CubicalGeometry.StabilizerQuasiconvex

/-! It suffices to build finite observations of the finite orbit
banks of a subgroup core. The finite orbit banks are obtained
from the generators and a path to the element being separated. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.CubicalGeometry.Depth
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G T V : Type} [GroupLaw G] [MulAction G V] {ev : T→G} {X : SimpleGraph V}

structure FiniteLocalCoreObservations (H : Subgroup G) (U : Set V) (a b : V) (g : G) where
  Q : Type
  qGroup : Group Q
  qFinite : Finite Q
  quotient : @MonoidHom G Q _ qGroup.toMulOneClass.toMulOne
  W : Orbit G V→Type
  vertexAction : ∀ i,MulAction (MulAction.stabilizer G i.out) (W i)
  finite : ∀ i,Finite (W i)
  inhabited : ∀ i,Nonempty (W i)
  read : ∀ i : Orbit G V,(G⧸H)→W i
  kernel : letI := qGroup; letI := vertexAction
    ∀ i (k : MulAction.stabilizer G i.out),quotient k.val=1 → ∀ x : W i,k • x=x
  natural : letI := vertexAction
    ∀ i (k : MulAction.stabilizer G i.out) (z : G⧸H),
      coreCosetVisible H U i.out z → read i (k.val • z)=k • read i z
  trace : ∀ (z z' : G⧸H),
    coreCosetVisible H U a z → coreCosetVisible H U b z →
    coreCosetVisible H U a z' → coreCosetVisible H U b z' →
      (localCoreObservation H read b z=localCoreObservation H read b z' ↔
        localCoreObservation H read a z=localCoreObservation H read a z')
  different : localCoreObservation H read a (QuotientGroup.mk g)≠
    localCoreObservation H read a (QuotientGroup.mk 1)

theorem quasiconvex_separability_of_finite_core_observation_models
    (m : Marking ev) (tree : X.IsTree) (moves : WNPlane.TreeAction.Preserves G X)
    (safe : WithoutInversions G X) {a b : V} (edge : X.Adj a b)
    (one : ∀ x y,X.Adj x y → Cross G a b x y)
    (build : ∀ (H : Subgroup G) (R : ℕ),IsQuasiconvex m H R →
      ∀ (U : Set V) (g : G),g∉H → a∈U → b∈U → g⁻¹ • a∈U →
      (∀ (h : H) x,h.val • x∈U↔x∈U) → (X.induce U).Preconnected →
      (∃ (I : Type) (_ : Finite I) (at_ : I→V),
        ∀ x∈U,∃ (i : I) (h : H),h • at_ i=x) →
      (∃ (J : Type) (_ : Finite J) (at_ : J→X.Dart),
        ∀ e : X.Dart,e.fst∈U→e.snd∈U→∃ (j : J) (h : H),h • (at_ j).fst=e.fst ∧ h • (at_ j).snd=e.snd) →
      Nonempty (FiniteLocalCoreObservations H U a b g)) :
    QuasiconvexSubgroupSeparability m := by
  intro H R convex g outside
  let _ : Group.FG H := (Group.fg_iff_subgroup_fg H).mpr (finite_generators m H R convex)
  classical
  obtain ⟨U,atA,includes,stable,connected,vBank,eBank⟩ :=
    finitely_generated_tree_core (H:=H) tree (fun h _ _ e=>moves h.val e) a {b,g⁻¹ • a}
  have atB : b∈U := includes (Finset.mem_insert_self ..)
  have atG : g⁻¹ • a∈U := includes (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  obtain ⟨E⟩ := build H R convex U g outside atA atB atG stable connected vBank eBank
  let _ := E.qGroup
  let _ := E.qFinite
  let _ := E.vertexAction
  let _ := E.finite
  let _ := E.inhabited
  obtain ⟨N,separates⟩ := separate_subgroup_from_finite_local_core_observations H U E.quotient E.read tree moves safe
    edge one stable connected atA E.kernel E.natural E.trace g atG E.different
  refine ⟨saturation H N,inferInstance,subgroup_le_saturation H N,?_⟩
  intro hit
  obtain ⟨x,hx,read⟩ := saturation_same_class hit
  exact separates x hx (QuotientGroup.eq.mp read)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling.quasiconvex_separability_of_finite_core_observation_models

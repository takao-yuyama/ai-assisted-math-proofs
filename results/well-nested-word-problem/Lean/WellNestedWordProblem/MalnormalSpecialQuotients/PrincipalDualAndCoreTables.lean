import WellNestedWordProblem.MalnormalSpecialQuotients.QuasiconvexCoreObservationCriterion
import WellNestedWordProblem.MalnormalSpecialQuotients.CommonCoreCoordinate
import WellNestedWordProblem.MalnormalSpecialQuotients.SeparablePrincipalDualModel

/-! Compatible vertex kernels supply the common finite
coordinate and the torsion-free cover. Local observations
only need to record their fibres and the two boundary reads. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.Walls.CubicalCenter
open WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.CubicalGeometry.Depth
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G T V : Type} [GroupLaw G] [MulAction G V] {ev : T → G} {X : SimpleGraph V}

structure LocalCoreTable (H : Subgroup G) (U : Set V) (a b : V) (g : G) where
  W : Orbit G V → Type
  vertexAction : ∀ i, MulAction (MulAction.stabilizer G i.out) (W i)
  finite : ∀ i, Finite (W i)
  inhabited : ∀ i, Nonempty (W i)
  read : ∀ i : Orbit G V, (G⧸H) → W i
  natural : letI := vertexAction
    ∀ i (k : MulAction.stabilizer G i.out) (z : G⧸H),
      coreCosetVisible H U i.out z → read i (k.val • z) = k • read i z
  trace : ∀ (z z' : G⧸H),
    coreCosetVisible H U a z → coreCosetVisible H U b z →
    coreCosetVisible H U a z' → coreCosetVisible H U b z' →
      (localCoreObservation H read b z = localCoreObservation H read b z' ↔
        localCoreObservation H read a z = localCoreObservation H read a z')
  different : localCoreObservation H read a (QuotientGroup.mk g) ≠
    localCoreObservation H read a (QuotientGroup.mk 1)

theorem local_core_table_has_finite_common_coordinate
    (tree : X.IsTree) (moves : WNPlane.TreeAction.Preserves G X) (safe : WithoutInversions G X)
    {a b : V} (edge : X.Adj a b) (one : ∀ x y, X.Adj x y → Cross G a b x y)
    (sync : CofinalCompatibleVertexKernels (G:=G) a b)
    {H : Subgroup G} {U : Set V} {g : G} (B : LocalCoreTable H U a b g) :
    Nonempty (FiniteLocalCoreObservations H U a b g) := by
  let _ := B.vertexAction
  let _ := B.finite
  obtain ⟨N, kernel⟩ := common_coordinate_for_finite_vertex_actions tree moves safe edge one sync B.W
  exact ⟨{
    Q := G⧸N.toSubgroup
    qGroup := inferInstance
    qFinite := inferInstance
    quotient := QuotientGroup.mk' N.toSubgroup
    W := B.W
    vertexAction := B.vertexAction
    finite := B.finite
    inhabited := B.inhabited
    read := B.read
    kernel := kernel
    natural := B.natural
    trace := B.trace
    different := B.different }⟩

theorem virtual_special_from_principal_dual_and_core_tables
    (m : Marking ev) (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
    {seeds : List (Set G)} (disc : Discrete seeds) (family : LocalFamily seeds)
    (stabs : letI := vertexAction disc; ∀ x : Vertices seeds, Finite (MulAction.stabilizer G x))
    (tree : X.IsTree) (moves : WNPlane.TreeAction.Preserves G X) (safe : WithoutInversions G X)
    {a b : V} (edge : X.Adj a b) (one : ∀ x y, X.Adj x y → Cross G a b x y)
    (sync : CofinalCompatibleVertexKernels (G:=G) a b)
    (models : ∀ i : Orbit G V, VirtualFiniteSpecialModel (MulAction.stabilizer G i.out))
    (table : ∀ (H : Subgroup G) (R : ℕ), IsQuasiconvex m H R →
      ∀ (U : Set V) (g : G), g ∉ H → a ∈ U → b ∈ U → g⁻¹ • a ∈ U →
      (∀ (h : H) x, h.val • x ∈ U ↔ x ∈ U) → (X.induce U).Preconnected →
      (∃ (I : Type) (_ : Finite I) (at_ : I → V),
        ∀ x ∈ U, ∃ (i : I) (h : H), h • at_ i = x) →
      (∃ (J : Type) (_ : Finite J) (at_ : J → X.Dart),
        ∀ e : X.Dart, e.fst ∈ U → e.snd ∈ U →
          ∃ (j : J) (h : H), h • (at_ j).fst = e.fst ∧ h • (at_ j).snd = e.snd) →
      Nonempty (LocalCoreTable H U a b g)) :
    VirtualFiniteSpecialModel G := by
  have separate := quasiconvex_separability_of_finite_core_observation_models m tree moves safe edge one
    (fun H q hQ U g out atA atB atG inv connected vBank eBank => by
      obtain ⟨B⟩ := table H q hQ U g out atA atB atG inv connected vBank eBank
      exact local_core_table_has_finite_common_coordinate tree moves safe edge one sync B)
  have each (i : Orbit G V) : ∃ P : FiniteIndexNormalSubgroup (MulAction.stabilizer G i.out),
      ∀ g, g ∈ P.toSubgroup → IsOfFinOrder g → g = 1 := by
    obtain ⟨P,_,torsion⟩ := model_covers (models i) ∅ (by simp)
    exact ⟨P,torsion⟩
  choose P torsion using each
  obtain ⟨K,smaller,compatible⟩ := sync P
  exact special_model_of_quasiconvex_separability_and_compatible_covers m C hyp
    disc family stabs separate tree moves safe edge one K
    (fun i g hg => torsion i g (smaller i hg)) compatible

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling.virtual_special_from_principal_dual_and_core_tables

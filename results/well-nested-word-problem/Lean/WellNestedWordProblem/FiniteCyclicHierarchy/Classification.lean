import WNFiniteTorsionClassification
import WellNestedWordProblem.FiniteCyclicHierarchy.Tree
import WNBoundaryNoGlobalCut
import WNBassFiniteVertexStabilizers
import Mathlib.GroupTheory.ResiduallyFinite

/-! The classification via a finite hierarchy over trivial and infinite cyclic
groups. Its external inputs are explicit hypotheses on the classification
theorem. The hierarchy is given by a finite height and a finite quotient
tree action at every internal vertex. -/

namespace WellNestedWordProblem.Classification

open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WNPlane.FreeFactors
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.RayBoundary
open WellNestedWordProblem.Geometry.CyclicStabilizers (CyclicSplitting)
open WellNestedWordProblem.ResidualFreeFactors (Indecomposable)
open WellNestedWordProblem.RelativeSurfaceMaps
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] WNPlane.projectInstance

/-- A height bound for a hierarchy over cyclic groups. The leaf constructors
allow shorter branches. At a rigid leaf, free indecomposability and the absence
of a cyclic splitting record the two parts of the terminal condition. -/
inductive _root_.WellNestedWordProblem.FiniteCyclicHierarchy : (G : Type) → [Group G] → ℕ → Prop where
  | trivial {G : Type} [Group G] {height : ℕ} (small : Subsingleton G) :
      FiniteCyclicHierarchy G height
  | cyclic {G : Type} [Group G] {height : ℕ} (infiniteCyclic : Nonempty (Multiplicative ℤ ≃* G)) :
      FiniteCyclicHierarchy G height
  | rigid {G : Type} [Group G] {height : ℕ} (ind : Indecomposable G) (unsplit : ¬ CyclicSplitting G) :
      FiniteCyclicHierarchy G height
  | split {G : Type} [Group G] {height : ℕ} {V : Type} {t : Rooted V} (a : Action G V t)
      (no : NoInversion a) (vertices : FiniteOrbits a) (edges : FiniteEdgeOrbits a)
      (unfixed : ¬ ∃ v, ∀ g, a.act g v = v)
      (edgeCyclic : ∀ x y, t.Adj x y → IsCyclic (Fix a x ⊓ Fix a y : Subgroup G))
      (children : ∀ v, FiniteCyclicHierarchy (Fix a v) height) :
      FiniteCyclicHierarchy G (height + 1)

/-- The strong accessibility input for torsion-free hyperbolic groups, in
the rooted-tree model used by the hierarchy. -/
def _root_.WellNestedWordProblem.FiniteCyclicHierarchy.Existence : Prop :=
  ∀ (G : Type) [Group G] [Group.FG G] {T : Type} {ev : T → G} (m : Marking ev) (C : ℕ),
    Rips.FourPoint (wordDistance m) C → (∀ g : G, IsOfFinOrder g → g = 1) →
      ∃ height, FiniteCyclicHierarchy G height

/-- The no-global-cut-point input on the ordinary boundary of a one-ended
torsion-free hyperbolic group. -/
def OneEndedBoundaryHasNoGlobalCutPoints : Prop :=
  ∀ (G : Type) [Group G] [Infinite G] {T : Type} {ev : T → G} (m : Marking ev) (C : ℕ),
    Rips.FourPoint (wordDistance m) C → (∀ g : G, IsOfFinOrder g → g = 1) → OneEnded ev →
      ∀ p : Boundary (wordDistance m) (1 : G), IsPreconnected ({p}ᶜ : Set _)

/-- The algebraic annulus input with relative ends measured on the ordinary
Schreier graph of the infinite cyclic subgroup. -/
def AlgebraicAnnulus : Prop :=
  ∀ (G : Type) [Group G] [Infinite G] {T : Type} {ev : T → G} (m : Marking ev) (C : ℕ),
    Rips.FourPoint (wordDistance m) C → (∀ g : G, IsOfFinOrder g → g = 1) → OneEnded ev →
      ∀ a : G, Function.Injective (fun z : ℤ => a ^ z) → Nontrivial (Schreier.graph m a).end →
        CyclicSplitting G

/-- The induction uses only the obstruction at a torsion-free rigid
leaf of the hierarchy. -/
def RigidHierarchyObstruction : Prop :=
  ∀ (G : Type) [Group G] [Group.FG G], (∀ g : G, IsOfFinOrder g → g = 1) →
    HasWellNestedWordProblem G → (¬ ∃ H : Subgroup G, H.FiniteIndex ∧ IsFreeGroup H) →
      Indecomposable G → (¬ CyclicSplitting G) → False

variable {G : Type} [Group G]

/-- The non-virtually-free rigid leaf produces relative ends at an infinite
cyclic subgroup, contradicting the prescribed absence of a cyclic splitting. -/
theorem rigid_hierarchy_obstruction [Group.FG G]
    (noCut : OneEndedBoundaryHasNoGlobalCutPoints) (annulus : AlgebraicAnnulus)
    (tf : ∀ g : G, IsOfFinOrder g → g = 1) (wp : HasWellNestedWordProblem G)
    (bad : ¬ ∃ H : Subgroup G, H.FiniteIndex ∧ IsFreeGroup H)
    (ind : Indecomposable G) (unsplit : ¬ CyclicSplitting G) : False := by
  let _ : Infinite G := by
    by_contra! finite
    let _ := finite
    exact bad ((WellNestedWordProblem.FreeIndex.isVirtuallyFree_iff_exists_finiteIndex_and_isFreeGroup G).mp WNPlane.finite_free)
  obtain ⟨T, ev, ⟨mm⟩⟩ := WNPlane.fg_marking G
  let m := TreeAdjoiningLanguages.MonoidWordMarking.symmetrize mm
  have gram := (hasWellNestedWordProblem_iff_isWellNestedMCFL (TreeAdjoiningLanguages.MonoidWordMarking.ofSymmetric m)).mp wp
  obtain ⟨C, hyp⟩ := (geometric_conclusions m gram).1
  have one := WellNestedWordProblem.BassSerre.one_ended_of_indecomposable m tf ind bad
  let _ := locally_connected_of_uncut m C hyp one (noCut G m C hyp tf one)
  obtain ⟨a, infiniteOrder, ends⟩ := cyclic_relative_ends m gram one
  exact unsplit (annulus G m C hyp tf one a infiniteOrder ends)

/-- Induction on the height proves virtual freeness. At an internal vertex,
the induction hypothesis makes every torsion-free vertex stabilizer free. -/
theorem virtually_free_of_finite_cyclic_hierarchy_of_rigid_obstruction
    (surfaces : Relative.Existence) (obstruction : RigidHierarchyObstruction)
    {height : ℕ} (hierarchy : FiniteCyclicHierarchy G height) :
    ∀ [Group.FG G], (∀ g : G, IsOfFinOrder g → g = 1) → HasWellNestedWordProblem G →
      ∃ H : Subgroup G, H.FiniteIndex ∧ IsFreeGroup H := by
  induction hierarchy with
  | @trivial K _ _ small =>
    intro _ _ _
    let _ := small
    let _ : Finite K := Finite.of_subsingleton
    exact (WellNestedWordProblem.FreeIndex.isVirtuallyFree_iff_exists_finiteIndex_and_isFreeGroup K).mp WNPlane.finite_free
  | cyclic infiniteCyclic =>
    intro _ _ _
    obtain ⟨e⟩ := infiniteCyclic
    let _ := IsFreeGroup.ofMulEquiv ((FreeGroup.mulEquivIntOfUnique (α := Unit)).trans e)
    exact ⟨⊤, inferInstance, IsFreeGroup.ofMulEquiv Subgroup.topEquiv.symm⟩
  | @rigid K _ _ ind unsplit =>
    intro _ tf wp
    by_contra bad
    exact obstruction K tf wp bad ind unsplit
  | split a no _ edges _ edgeCyclic _ ih =>
    intro _ tf wp
    by_contra bad
    have vertexFree (v : _) : IsFreeGroup (Fix a v) := by
      let _ := WellNestedWordProblem.BassSerre.fg_fix_of_cyclic_edges a no edges edgeCyclic v
      let H := Fix a v
      have torsionFree := torsionfree_preimage tf H.subtype H.subtype_injective
      have lang := word_problem_of_embedding wp H.subtype H.subtype_injective
      exact free_of_virtually_free torsionFree (ih v torsionFree lang)
    exact free_vertex_hierarchy_obstruction surfaces wp tf bad a no edgeCyclic vertexFree

theorem virtually_free_of_finite_cyclic_hierarchy
    (surfaces : Relative.Existence) (noCut : OneEndedBoundaryHasNoGlobalCutPoints)
    (annulus : AlgebraicAnnulus) {height : ℕ} (hierarchy : FiniteCyclicHierarchy G height) :
    ∀ [Group.FG G], (∀ g : G, IsOfFinOrder g → g = 1) → HasWellNestedWordProblem G →
      ∃ H : Subgroup G, H.FiniteIndex ∧ IsFreeGroup H :=
  virtually_free_of_finite_cyclic_hierarchy_of_rigid_obstruction surfaces
    (fun _ _ _ => rigid_hierarchy_obstruction noCut annulus) hierarchy

/-- Pass to a torsion-free subgroup of finite index, then use the
hierarchy induction with its rigid leaf obstruction. -/
theorem virtually_free_of_prime_torsion_separation_and_hierarchy [Group.FG G]
    {T : Type} {ev : T → G} (m : Marking ev) (separate : PrimeTorsionSeparation m)
    (accessibility : FiniteCyclicHierarchy.Existence) (surfaces : Relative.Existence)
    (obstruction : RigidHierarchyObstruction) (wp : HasWellNestedWordProblem G) :
    ∃ H : Subgroup G, H.FiniteIndex ∧ IsFreeGroup H := by
  obtain ⟨N, _, index, nt⟩ := torsionfree_index_of_prime_torsion_separation m separate wp
  let _ := index
  have tf (g : N) (finite : IsOfFinOrder g) : g = 1 := by
    obtain ⟨k, pos, eq⟩ := finite.exists_pow_eq_one
    apply Subtype.ext
    exact nt g g.property (isOfFinOrder_iff_pow_eq_one.mpr ⟨k, pos, congrArg Subtype.val eq⟩)
  have lang := word_problem_of_embedding wp N.subtype N.subtype_injective
  obtain ⟨U, value, ⟨mm⟩⟩ := WNPlane.fg_marking N
  let mark := TreeAdjoiningLanguages.MonoidWordMarking.symmetrize mm
  obtain ⟨C, hyp⟩ := (geometric_conclusions mark ((hasWellNestedWordProblem_iff_isWellNestedMCFL (TreeAdjoiningLanguages.MonoidWordMarking.ofSymmetric mark)).mp lang)).1
  obtain ⟨_, hierarchy⟩ := accessibility N mark C hyp tf
  have free := virtually_free_of_finite_cyclic_hierarchy_of_rigid_obstruction surfaces obstruction hierarchy tf lang
  exact (WellNestedWordProblem.FreeIndex.isVirtuallyFree_iff_exists_finiteIndex_and_isFreeGroup G).mp
    (WNPlane.finite_index_extension N ((WellNestedWordProblem.FreeIndex.isVirtuallyFree_iff_exists_finiteIndex_and_isFreeGroup N).mpr free))

/-- Classification under the external inputs of the finite-hierarchy proof.
The sufficient direction is the existing finite-index free subgroup theorem. -/
theorem classification_of_prime_torsion_separation_and_hierarchy [Group.FG G]
    {T : Type} {ev : T → G} (m : Marking ev) (separate : PrimeTorsionSeparation m)
    (accessibility : FiniteCyclicHierarchy.Existence) (surfaces : Relative.Existence)
    (noCut : OneEndedBoundaryHasNoGlobalCutPoints) (annulus : AlgebraicAnnulus) :
    HasWellNestedWordProblem G ↔ ∃ H : Subgroup G, H.FiniteIndex ∧ IsFreeGroup H :=
  ⟨virtually_free_of_prime_torsion_separation_and_hierarchy m separate accessibility surfaces
    (fun _ _ _ => rigid_hierarchy_obstruction noCut annulus), hasWellNestedWordProblem_of_exists_finiteIndex_and_isFreeGroup⟩

/-- A proof of residual finiteness supplies the prime-order input by
Mathlib's separation theorem for finite-index normal subgroups. -/
theorem classification_of_residual_finiteness_and_hierarchy [Group.FG G] [Group.ResiduallyFinite G]
    (accessibility : FiniteCyclicHierarchy.Existence) (surfaces : Relative.Existence)
    (noCut : OneEndedBoundaryHasNoGlobalCutPoints) (annulus : AlgebraicAnnulus) :
    HasWellNestedWordProblem G ↔ ∃ H : Subgroup G, H.FiniteIndex ∧ IsFreeGroup H := by
  obtain ⟨T, ev, ⟨mm⟩⟩ := WNPlane.fg_marking G
  let m := TreeAdjoiningLanguages.MonoidWordMarking.symmetrize mm
  refine classification_of_prime_torsion_separation_and_hierarchy m ?_ accessibility surfaces noCut annulus
  intro _ _ _ y _ prime
  exact Group.exists_finiteIndexNormalSubgroup_notMem y (fun eq => prime.ne_one (orderOf_eq_one_iff.mpr eq))

end WellNestedWordProblem.Classification

#print axioms WellNestedWordProblem.Classification.rigid_hierarchy_obstruction
#print axioms WellNestedWordProblem.Classification.virtually_free_of_finite_cyclic_hierarchy
#print axioms WellNestedWordProblem.Classification.classification_of_prime_torsion_separation_and_hierarchy
#print axioms WellNestedWordProblem.Classification.classification_of_residual_finiteness_and_hierarchy

import WellNestedWordProblem.FiniteCyclicHierarchy.Assembly
import WellNestedWordProblem.RelativeSurfaceMaps.FreeProductTree

/-! A counterexample has a seed splitting. Conversely, in any suitable
tree action of a counterexample, a finitely generated vertex stabilizer
is again a counterexample. -/

namespace WellNestedWordProblem.FiniteCyclicHierarchy

open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision
open WNPlane.FreeFactors WellNestedWordProblem.Classification
open WellNestedWordProblem.ResidualFreeFactors
open WellNestedWordProblem.Geometry.CyclicStabilizers (CyclicSplitting)
attribute [local instance] WNPlane.projectInstance

variable {G V : Type} [Group G] {t : Rooted V}

theorem hierarchy_of_cyclic (tf : ∀ g : G, IsOfFinOrder g → g = 1) (cyclic : IsCyclic G) :
    FiniteCyclicHierarchy G 0 := by
  let _ := cyclic
  rcases subsingleton_or_nontrivial G with small | large
  · exact .trivial small
  · let _ := large
    obtain ⟨g, nonidentity⟩ := exists_ne (1 : G)
    let _ : Infinite G := Infinite.of_injective (fun n : ℤ => g ^ n)
      (injective_zpow_iff_not_isOfFinOrder.mpr (fun h => nonidentity (tf g h)))
    obtain ⟨z, top⟩ := isCyclic_iff_exists_zpowers_eq_top.mp cyclic
    exact .cyclic ⟨intEquivOfZPowersEqTop z top⟩

private theorem proper_factor (d : Factorization G) [Nontrivial d.I] (i : d.I) :
    (Monoid.CoprodI.of (M := d.F) (i := i)).range ≠ ⊤ := by
  classical
  obtain ⟨j, ji⟩ := exists_ne i
  let p := Monoid.CoprodI.lift (Pi.mulSingle j (MonoidHom.id (d.F j)))
  obtain ⟨b, different⟩ := exists_ne (1 : d.F j)
  intro top
  have mem : Monoid.CoprodI.of (i := j) b ∈ (Monoid.CoprodI.of (M := d.F) (i := i)).range := by
    rw [top]
    trivial
  obtain ⟨a, eq⟩ := mem
  have image := congrArg (fun x => p x) eq
  simp [p, Monoid.CoprodI.lift_of, Pi.mulSingle_eq_of_ne ji.symm] at image
  exact different image.symm

/-- The seed for a resolution can be chosen with all edge stabilizers
trivial, or with all edge stabilizers infinite cyclic. -/
structure SeedTree (G : Type) [Group G] where
  V : Type
  tree : Rooted V
  action : Action G V tree
  noInversion : NoInversion action
  unfixed : ¬ ∃ v, ∀ g, action.act g v = v
  edges :
    (∀ x y, tree.Adj x y → Subsingleton (Fix action x ⊓ Fix action y : Subgroup G)) ∨
    (∀ x y, tree.Adj x y →
      Nonempty (Multiplicative ℤ ≃* (Fix action x ⊓ Fix action y : Subgroup G)))

theorem seed_of_no_hierarchy (bad : ¬ ∃ h, FiniteCyclicHierarchy G h) :
    Nonempty (SeedTree G) := by
  classical
  by_cases indecomp : Indecomposable G
  · have splitting : CyclicSplitting G := by
      by_contra no
      exact bad ⟨0, .rigid indecomp no⟩
    obtain ⟨V, tree, act, no, _, _, unfixed, edges⟩ := splitting
    exact ⟨⟨V, tree, act, no, unfixed, Or.inr edges⟩⟩
  · obtain ⟨d, card⟩ : ∃ d : Factorization G, 1 < Fintype.card d.I := by
      simpa only [Indecomposable, not_forall, not_le] using indecomp
    let _ : Nontrivial d.I := Fintype.one_lt_card_iff_nontrivial.mp card
    let a := WellNestedWordProblem.RelativeSurfaceMaps.FreeProductTree.act d.F
    let A := reindexAction a d.iso.symm
    refine ⟨⟨_, _, A, fun g => WellNestedWordProblem.RelativeSurfaceMaps.FreeProductTree.no_inversion d.F (d.iso.symm g),
      reindex_unfixed a d.iso.symm (WellNestedWordProblem.RelativeSurfaceMaps.FreeProductTree.no_global_fixed d.F (proper_factor d)),
      Or.inl ?_⟩⟩
    intro x y adjacent
    let _ := WellNestedWordProblem.RelativeSurfaceMaps.FreeProductTree.trivial_edges d.F ⟨x, y, adjacent⟩
    let toEdge : (Fix A x ⊓ Fix A y : Subgroup G) → WellNestedWordProblem.BassSerre.Rim (a := a) ⟨x, y, adjacent⟩ :=
      fun g => ⟨d.iso.symm g.val, g.property⟩
    exact (show Function.Injective toEdge from fun _ _ h =>
      Subtype.ext (d.iso.symm.injective (congrArg Subtype.val h))).subsingleton

/-- A finitely generated counterexample acting on a tree without edge
inversions and with cyclic edge groups has a finitely generated
counterexample among the vertex stabilizers. -/
theorem bad_stabilizer_of_tree [Group.FG G] [MulAction G V] {X : SimpleGraph V}
    (tree : X.IsTree) (preserves : WNPlane.TreeAction.Preserves G X)
    (no : ∀ (g : G) x y, X.Adj x y → g • x = y → g • y ≠ x)
    (cyclic : ∀ x y, X.Adj x y →
      IsCyclic (MulAction.stabilizer G x ⊓ MulAction.stabilizer G y : Subgroup G))
    (bad : ¬ ∃ h, FiniteCyclicHierarchy G h) :
    ∃ v : V, Group.FG (MulAction.stabilizer G v) ∧
      ¬ ∃ h, FiniteCyclicHierarchy (MulAction.stabilizer G v) h := by
  classical
  by_cases fixed : ∃ v : V, ∀ g : G, g • v = v
  · obtain ⟨v, all⟩ := fixed
    have top : MulAction.stabilizer G v = ⊤ := top_unique (fun g _ => all g)
    let e : MulAction.stabilizer G v ≃* G := (MulEquiv.subgroupCongr top).trans Subgroup.topEquiv
    exact ⟨v, Group.fg_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective,
      fun ⟨h, hier⟩ => bad ⟨h, hier.of_mulEquiv e⟩⟩
  · obtain ⟨Y, D, a, moves, adjacent, vo, eo⟩ := fg_subtree_action tree preserves
    have noFlip : NoInversion a := by
      intro g x y adj swap back
      apply no g x.val y.val (adjacent adj)
      · exact (moves g x).symm.trans (congrArg Subtype.val swap)
      · exact (moves g y).symm.trans (congrArg Subtype.val back)
    have noFixed : ¬ ∃ x, ∀ g, a.act g x = x := by
      rintro ⟨x, fixes⟩
      exact fixed ⟨x.val, fun g => (moves g x).symm.trans (congrArg Subtype.val (fixes g))⟩
    have stabs (v : Y) : Fix a v = MulAction.stabilizer G v.val := by
      ext g
      exact ⟨fun h => (moves g v).symm.trans (congrArg Subtype.val h),
        fun h => Subtype.ext ((moves g v).trans h)⟩
    have rims (x y : Y) (adj : D.Adj x y) : IsCyclic (Fix a x ⊓ Fix a y : Subgroup G) := by
      rw [stabs, stabs]
      exact cyclic x.val y.val (adjacent adj)
    obtain ⟨v, counterexample⟩ := FiniteCyclicHierarchy.exists_bad_stabilizer a noFlip vo eo noFixed rims bad
    exact ⟨v.val, stabs v ▸ WellNestedWordProblem.BassSerre.fg_fix_of_cyclic_edges a noFlip eo rims v,
      stabs v ▸ counterexample⟩

end WellNestedWordProblem.FiniteCyclicHierarchy

#print axioms WellNestedWordProblem.FiniteCyclicHierarchy.seed_of_no_hierarchy
#print axioms WellNestedWordProblem.FiniteCyclicHierarchy.bad_stabilizer_of_tree

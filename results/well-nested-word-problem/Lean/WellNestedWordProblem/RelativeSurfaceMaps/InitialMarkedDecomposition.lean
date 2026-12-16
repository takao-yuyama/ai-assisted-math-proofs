import WellNestedWordProblem.RelativeSurfaceMaps.ExplicitRelativeCyclicActions
import WellNestedWordProblem.RelativeSurfaceMaps.BuildPhysicalAtlas
import WellNestedWordProblem.RelativeSurfaceMaps.CoreLeaflessness
import WellNestedWordProblem.RelativeSurfaceMaps.TerminalRefinement

/-! Pass from a relative cyclic tree to the first marked atlas for
Wilton's refinement argument. Pruning the tree of cylinders preserves
the ellipticity of every prescribed peripheral subgroup. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.Refinement

open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WellNestedWordProblem.BassSerre WellNestedWordProblem.BassSerre.Cylinders
open WellNestedWordProblem.BassSerre.CyclicVertex WNPlane.FreeFactors
open WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree WellNestedWordProblem.RelativeSurfaceMaps.LeafQuotients
open WellNestedMCFG MullerSchupp.GrammarDifferences TreeAdjoiningLanguages.MonoidWordMarking WellNestedWordProblem.GraphPair.Whitehead
attribute [local instance] WNPlane.projectInstance

namespace RelativeCyclicTree

variable {G P : Type} [Group G] {marks : P → G} (S : RelativeCyclicTree marks)

private theorem live_and_cyclic (tf : ∀ x : G, IsOfFinOrder x → x = 1) :
    LiveEdges S.action ∧ CyclicEdges S.action := by
  constructor
  · intro x y adj
    obtain ⟨e⟩ := S.cyclic_edges ⟨x,y,adj⟩
    let a := e (Multiplicative.ofAdd 1)
    have live : a.val ≠ 1 := by
      intro unit
      have eq : a = 1 := Subtype.ext unit
      exact (by decide : (1 : ℤ) ≠ 0) (e.injective (eq.trans e.map_one.symm))
    exact ⟨a.val,(WNPlane.MapDirections.infinite_iff _).mpr (fun q => live (tf _ q)),
      a.property.1,a.property.2⟩
  · intro i
    obtain ⟨e⟩ := S.cyclic_edges i
    refine ⟨e (Multiplicative.ofAdd 1),fun g => ?_⟩
    refine ⟨(e.symm g).toAdd,?_⟩
    rw [← map_zpow]
    have eq : Multiplicative.ofAdd (1 : ℤ) ^ (e.symm g).toAdd = e.symm g := by
      change Multiplicative.ofAdd ((e.symm g).toAdd • (1 : ℤ)) = e.symm g
      simp only [zsmul_eq_mul,mul_one,Int.cast_id]
      rfl
    exact (congrArg e eq).trans (e.apply_symm_apply g)

variable {B : Type} [Fintype B] [DecidableEq B] {rims : P → FreeGroup B}

/-- Start marked cyclic refinement at the pruned tree of cylinders of
any relative cyclic splitting of the prescribed free group. -/
theorem initial_decomposition (S : RelativeCyclicTree rims) :
    ∃ D : CyclicDecomposition B 0,
      (∀ v, ¬ Pruning.Terminal D.tree v) ∧
      (¬ ∃ v, ∀ g : FreeGroup B, D.act.act g v = v) ∧
      ∀ i, Elliptic D.act (Subgroup.zpowers (rims i)) := by
  classical
  let _ : Group.FG (FreeGroup B) := Group.fg_def.mpr
    ⟨Finset.univ.image (@FreeGroup.of B),by
      simpa only [Finset.coe_image,Finset.coe_univ,Set.image_univ] using FreeGroup.closure_range_of B⟩
  have language := WellNestedWordProblem.hasWellNestedWordProblem_of_exists_finiteIndex_and_isFreeGroup (G := FreeGroup B)
    ⟨⊤,inferInstance,IsFreeGroup.ofMulEquiv (Subgroup.topEquiv (G := FreeGroup B)).symm⟩
  obtain ⟨A,ev,⟨symmetric⟩⟩ := WNPlane.fg_marking (FreeGroup B)
  let m := TreeAdjoiningLanguages.MonoidWordMarking.ofSymmetric (TreeAdjoiningLanguages.MonoidWordMarking.symmetrize symmetric)
  have wp := (WellNestedWordProblem.hasWellNestedWordProblem_iff_isWellNestedMCFL m).mp language
  have tf (g : FreeGroup B) (fin : IsOfFinOrder g) : g = 1 := (isOfFinOrder_iff_eq_one g).mp fin
  obtain ⟨live,cyclic⟩ := S.live_and_cyclic tf
  obtain ⟨x,y,_,adj,_⟩ := Pruning.branch S.tree.root (S.leafless S.tree.root)
  obtain ⟨e,_⟩ := endpoints S.tree adj
  let c := cylinder S.tree (Cylinders.direction live) e
  obtain ⟨v,_,_,_,_,branch,_⟩ := two_persistent_tips live cyclic m wp tf S.finite_edges S.leafless c
  obtain ⟨atlas,distinct,nonabelian,ports,proper⟩ :=
    physical_atlas live cyclic m wp v branch tf S.finite_vertices S.finite_edges
  obtain ⟨X,Xfinite,Xeq,⟨basis⟩⟩ := atlas.choose_finite_bases (fun _ => inferInstance)
  let D : CyclicDecomposition B 0 := {
    V := CoreNode live v branch
    tree := core live v branch
    act := coreAction live cyclic m wp v branch
    atlas := atlas
    X := X
    finiteBasis := Xfinite
    decideBasis := Xeq
    basis := basis
    nonabelian := nonabelian
    nonisolated := ports
    markedCenters := Fin.elim0
    reduced := fun c h => Or.inl (proper c h)
    distinct := distinct }
  have same := core_elliptic_iff live cyclic m wp v branch S.no_inversion tf S.finite_edges S.leafless
  refine ⟨D,core_leafless live cyclic m wp v branch tf S.finite_edges S.leafless,?_,?_⟩
  · rintro ⟨x,all⟩
    apply S.no_global_fixed
    obtain ⟨y,here⟩ := (same ⊤).mp ⟨x,fun g _ => all g⟩
    exact ⟨y,fun g => here (Subgroup.mem_top g)⟩
  · intro i
    obtain ⟨x,fixed⟩ := S.fixed_mark i
    exact (same (Subgroup.zpowers (rims i))).mpr ⟨x,Subgroup.zpowers_le.mpr fixed⟩

end RelativeCyclicTree

/-- Either explicit cyclic splitting from the Whitehead criterion
starts the marked refinement procedure with the original marks. -/
theorem initial_of_explicit_splitting {I E : Type} [Fintype E] [DecidableEq E]
    (w : Multiword I E) (split : RelativeAmalgam w ∨ RelativeHNN w) :
    ∃ D : CyclicDecomposition E 0,
      (∀ v, ¬ Pruning.Terminal D.tree v) ∧
      (¬ ∃ v, ∀ g : FreeGroup E, D.act.act g v = v) ∧
      ∀ i, Elliptic D.act (Subgroup.zpowers (eval (w i))) := by
  obtain ⟨S⟩ := split.elim (RelativeAmalgam.exists_cyclic_tree w) (RelativeHNN.exists_cyclic_tree w)
  exact S.initial_decomposition

end WellNestedWordProblem.RelativeSurfaceMaps.Refinement

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.Refinement.RelativeCyclicTree.initial_decomposition
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.Refinement.initial_of_explicit_splitting

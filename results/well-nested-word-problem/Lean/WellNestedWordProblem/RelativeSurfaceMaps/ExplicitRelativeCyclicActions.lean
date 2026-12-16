import WellNestedWordProblem.RelativeSurfaceMaps.HNNTreeAction
import WellNestedWordProblem.RelativeSurfaceMaps.AmalgamTreeAction
import WNGraphPairRelativeLetters
import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas

/-! The particular relative amalgam and HNN certificates used by the
Whitehead argument provide actual cyclic trees, with all prescribed
peripheral elements elliptic. -/

namespace WellNestedWordProblem.GraphPair.Whitehead

open Monoid WellNestedWordProblem.RelativeSurfaceMaps WellNestedWordProblem.RelativeSurfaceMaps.Refinement

private theorem infinite_cyclic_in_free {G E : Type} [Group G] (f : G →* FreeGroup E)
    (faithful : Function.Injective f) {x : G} (nonunit : x ≠ 1) :
    Nonempty (Multiplicative ℤ ≃* Subgroup.zpowers x) := by
  have live : ¬ IsOfFinOrder x := by
    intro finite
    obtain ⟨n,pos,nil⟩ := finite.exists_pow_eq_one
    have killed : f x ^ n = 1 := by rw [← map_pow,nil,map_one]
    have eq := (isOfFinOrder_iff_eq_one (f x)).mp
      (isOfFinOrder_iff_pow_eq_one.mpr ⟨n,pos,killed⟩)
    exact nonunit (faithful (eq.trans f.map_one.symm))
  have injective : Function.Injective (zpowersHom G x) := by
    intro r s eq
    exact congrArg Multiplicative.ofAdd (injective_zpow_iff_not_isOfFinOrder.mpr live eq)
  exact ⟨(MonoidHom.ofInjective injective).trans
    (MulEquiv.subgroupCongr (Subgroup.range_zpowersHom x))⟩

variable {J E : Type} (w : Multiword J E)

/-- The relative cyclic amalgam certificate gives a leafless, nontrivial
cyclic tree with finite quotient. -/
theorem RelativeAmalgam.exists_cyclic_tree (h : RelativeAmalgam w) :
    Nonempty (RelativeCyclicTree (fun j => eval (w j))) := by
  classical
  obtain ⟨A,B,ga,gb,nb,a,ha,proper,e,carried⟩ := h
  let _ := ga
  let _ := gb
  let _ := nb
  let C := Subgroup.zpowers a
  let φ := PeripheralAmalgam.attach C B
  let _ (i : Bool) : DecidableEq (PeripheralAmalgam.Vertex C B i) := Classical.decEq _
  let d := (PushoutI.NormalWord.transversal_nonempty φ (PeripheralAmalgam.attach_injective C B)).some
  let f : A →* FreeGroup E := e.symm.toMonoidHom.comp (PushoutI.of (φ := φ) true)
  have faithful : Function.Injective f :=
    e.symm.injective.comp (PushoutI.of_injective d.injective true)
  let R : RelativeCyclicTree (fun j => e (eval (w j))) := {
    V := AmalgamTree.Vertex φ
    tree := AmalgamTree.tree φ d
    action := AmalgamTree.action φ d
    no_inversion := AmalgamTree.no_inversion φ d
    leafless := AmalgamTree.leafless φ d (PeripheralAmalgam.proper C B proper)
    finite_vertices := AmalgamTree.finite_vertices φ d
    finite_edges := AmalgamTree.finite_edges φ d
    no_global_fixed := AmalgamTree.no_global_fixed φ d (PeripheralAmalgam.proper C B proper)
    cyclic_edges := AmalgamTree.edge_groups φ d (infinite_cyclic_in_free f faithful ha)
    fixed_mark j := AmalgamTree.elliptic_of_carried φ d _ (carried j) }
  exact ⟨R.pull e⟩

/-- The relative cyclic HNN certificate gives a leafless, nontrivial
cyclic tree with finite quotient. -/
theorem RelativeHNN.exists_cyclic_tree (h : RelativeHNN w) :
    Nonempty (RelativeCyclicTree (fun j => eval (w j))) := by
  classical
  obtain ⟨A,ga,a,ha,e,carried⟩ := h
  let _ := ga
  let C := Subgroup.zpowers a
  let B := PeripheralHNN.Base C
  let φ := PeripheralHNN.identify C
  let d : HNNExtension.NormalWord.TransversalPair B (PeripheralHNN.left C).range
      (PeripheralHNN.right C).range := Classical.choice (HNNExtension.NormalWord.TransversalPair.nonempty _ _ _)
  let f : A →* FreeGroup E :=
    e.symm.toMonoidHom.comp ((HNNExtension.of : B →* PeripheralHNN.Ext C).comp Coprod.inl)
  have vertexInj : Function.Injective (HNNExtension.of : B →* PeripheralHNN.Ext C) :=
    HNNExtension.of_injective (φ := φ)
  have leftInj : Function.Injective (Coprod.inl : A →* B) := Coprod.inl_injective
  have faithful : Function.Injective f := e.symm.injective.comp (vertexInj.comp leftInj)
  obtain ⟨c⟩ := infinite_cyclic_in_free f faithful ha
  let R : RelativeCyclicTree (fun j => e (eval (w j))) := {
    V := HNNTree.Vertex φ
    tree := HNNTree.tree φ d
    action := HNNTree.action φ d
    no_inversion := HNNTree.no_inversion φ d
    leafless := HNNTree.leafless φ d
    finite_vertices := HNNTree.finite_vertices φ d
    finite_edges := HNNTree.finite_edges φ d
    no_global_fixed := HNNTree.no_global_fixed φ d
    cyclic_edges := HNNTree.edge_groups φ d ⟨c.trans (PeripheralHNN.second C)⟩
    fixed_mark j := HNNTree.elliptic_of_carried φ d _ (carried j) }
  exact ⟨R.pull e⟩

end WellNestedWordProblem.GraphPair.Whitehead

#print axioms WellNestedWordProblem.GraphPair.Whitehead.RelativeAmalgam.exists_cyclic_tree
#print axioms WellNestedWordProblem.GraphPair.Whitehead.RelativeHNN.exists_cyclic_tree

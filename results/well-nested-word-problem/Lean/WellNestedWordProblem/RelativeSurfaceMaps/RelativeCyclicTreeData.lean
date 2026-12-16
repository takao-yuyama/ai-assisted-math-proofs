import WellNestedWordProblem.RelativeSurfaceMaps.EdgeSupport
import WNBassPrunedTree

/-! Data for a relative cyclic tree to be used in a cylinder
refinement. The required edge groups and orbit counts can be checked on
representatives, and the group law can be transported along an isomorphism. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.Refinement

open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WellNestedWordProblem.BassSerre WNPlane.FreeFactors
open WellNestedWordProblem.RelativeSurfaceMaps.CyclicDirections
attribute [local instance] WNPlane.projectInstance

variable {G H V : Type} [Group G] [Group H] {t : Rooted V}
variable (a : Action G V t)

theorem finite_edges_of_representatives {J : Type} [Fintype J] (seed : J → Edge t)
    (covers : ∀ e, ∃ j g, a.onEdge g (seed j) = e ∨ (a.onEdge g (seed j)).rev = e) :
    FiniteEdgeOrbits a := by
  classical
  let upper (j : J) : Upper t := (endpoints t (seed j).edge).choose
  let names := Finset.univ.toList.map upper
  refine ⟨names,fun e => ?_⟩
  let f : Edge t := ⟨e.val,t.parent e.val,.inl ⟨e.property,rfl⟩⟩
  obtain ⟨j,g,h⟩ := covers f
  have here := move_ends a g (endpoints t (seed j).edge).choose_spec
  refine ⟨upper j,List.mem_map.mpr ⟨j,by simp,rfl⟩,g,?_⟩
  apply ends_unique t (x := e.val) (y := t.parent e.val) _ (.inl ⟨rfl,rfl⟩)
  change Ends t (moveEdge a g (upper j)) f.src f.dst
  rcases h with same | reverse
  · rw [← same]
    exact here
  · rw [← reverse]
    exact here.swap t

theorem cyclic_edges_of_representatives {J : Type} (seed : J → Edge t)
    (covers : ∀ e, ∃ j g, a.onEdge g (seed j) = e ∨ (a.onEdge g (seed j)).rev = e)
    (cyclic : ∀ j, Nonempty (Multiplicative ℤ ≃* Rim (a := a) (seed j))) (e : Edge t) :
    Nonempty (Multiplicative ℤ ≃* Rim (a := a) e) := by
  obtain ⟨j,g,h⟩ := covers e
  obtain ⟨f⟩ := cyclic j
  let m := (Rim (a := a) (seed j)).equivMapOfInjective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective
  rcases h with eq | eq
  · rw [← eq,rim_move]
    exact ⟨f.trans m⟩
  · rw [← eq,rim_rev,rim_move]
    exact ⟨f.trans m⟩

variable {J : Type}

/-- A nontrivial cyclic tree relative to a fixed family of elements.
An elliptic mark is recorded by a fixed point for its generator. -/
structure RelativeCyclicTree (marks : J → G) where
  V : Type
  tree : Rooted V
  action : Action G V tree
  no_inversion : NoInversion action
  leafless : ∀ v, ¬ Pruning.Terminal tree v
  finite_vertices : FiniteOrbits action
  finite_edges : FiniteEdgeOrbits action
  no_global_fixed : ¬ ∃ v, ∀ g, action.act g v = v
  cyclic_edges : ∀ e : Edge tree, Nonempty (Multiplicative ℤ ≃* Rim (a := action) e)
  fixed_mark : ∀ j, ∃ v, action.act (marks j) v = v

namespace RelativeCyclicTree

def pullAction (a : Action H V t) (f : G ≃* H) : Action G V t where
  act g := a.act (f g)
  unit v := by change a.act (f 1) v = v; rw [map_one]; exact a.unit _
  mul g h v := by change a.act (f (g * h)) v = _; rw [map_mul]; exact a.mul _ _ _
  edge g {_ _} edge := a.edge (f g) edge

theorem pull_moveEdge (a : Action H V t) (f : G ≃* H) (g : G) (u : Upper t) :
    moveEdge (pullAction a f) g u = moveEdge a (f g) u :=
  ends_unique t (moveEdge_spec (pullAction a f) g u) (moveEdge_spec a (f g) u)

def pullRim (a : Action H V t) (f : G ≃* H) (e : Edge t) :
    Rim (a := pullAction a f) e ≃* Rim (a := a) e where
  toFun x := ⟨f x.val,x.property⟩
  invFun y := ⟨f.symm y.val,by
    change a.act (f (f.symm y.val)) e.src = e.src ∧ a.act (f (f.symm y.val)) e.dst = e.dst
    rw [f.apply_symm_apply]
    exact y.property⟩
  left_inv x := Subtype.ext (f.symm_apply_apply x.val)
  right_inv x := Subtype.ext (f.apply_symm_apply x.val)
  map_mul' x y := Subtype.ext (f.map_mul x.val y.val)

def pull (f : G ≃* H) {marks : J → G} (S : RelativeCyclicTree (f ∘ marks)) :
    RelativeCyclicTree marks where
  V := S.V
  tree := S.tree
  action := pullAction S.action f
  no_inversion g := S.no_inversion (f g)
  leafless := S.leafless
  finite_vertices := by
    obtain ⟨vs,all⟩ := S.finite_vertices
    refine ⟨vs,fun x => ?_⟩
    obtain ⟨y,inList,g,move⟩ := all x
    refine ⟨y,inList,f.symm g,?_⟩
    change S.action.act (f (f.symm g)) y = x
    rwa [f.apply_symm_apply]
  finite_edges := by
    obtain ⟨es,all⟩ := S.finite_edges
    refine ⟨es,fun e => ?_⟩
    obtain ⟨r,inList,g,move⟩ := all e
    exact ⟨r,inList,f.symm g,by rwa [pull_moveEdge,f.apply_symm_apply]⟩
  no_global_fixed := by
    rintro ⟨v,fixed⟩
    apply S.no_global_fixed
    refine ⟨v,fun g => ?_⟩
    have eq := fixed (f.symm g)
    change S.action.act (f (f.symm g)) v = v at eq
    rwa [f.apply_symm_apply] at eq
  cyclic_edges e := by
    obtain ⟨g⟩ := S.cyclic_edges e
    exact ⟨g.trans (pullRim S.action f e).symm⟩
  fixed_mark := S.fixed_mark

end RelativeCyclicTree
end WellNestedWordProblem.RelativeSurfaceMaps.Refinement

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.Refinement.RelativeCyclicTree.pull

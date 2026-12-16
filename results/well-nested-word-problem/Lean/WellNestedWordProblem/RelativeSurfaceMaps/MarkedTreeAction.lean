import WellNestedWordProblem.RelativeSurfaceMaps.PeripheralCyclicLeaves
import WellNestedWordProblem.RelativeSurfaceMaps.LeafOrbits
import WellNestedWordProblem.RelativeSurfaceMaps.LocalPortEllipticity
import WellNestedWordProblem.RelativeSurfaceMaps.RefinedEdgeGroups

/-! Complete a bipartite cyclic tree by placing each peripheral
element at a cyclic vertex, adding leaves where necessary. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree.Atlas

open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WellNestedWordProblem.BassSerre WellNestedWordProblem.BassSerre.CyclicVertex WNPlane.FreeFactors
open WellNestedWordProblem.RelativeSurfaceMaps.InducedTrees
open scoped Pointwise
attribute [local instance] WNPlane.projectInstance

variable {G V I : Type} [Group G] {t : Rooted V} {a : Action G V t}
variable (A : Atlas a) (mark : I → G) (fixed : ∀ i, ∃ v, a.act (mark i) v = v)

abbrev ExtendedVertex := V ⊕ A.MarkedLeaf mark
noncomputable abbrev extendedTree := Leaves.tree t (A.leafSite mark fixed)
noncomputable abbrev extendedAction :=
  Leaves.action a (A.leafSite mark fixed) (A.leafSite_compatible mark fixed)
noncomputable abbrev extendedSide := Leaves.side a (A.leafSite mark fixed)
  (A.leafSite_compatible mark fixed) A.side

local notation "U" => A.ExtendedVertex mark
local notation "T" => A.extendedTree mark fixed
local notation "B" => A.extendedAction mark fixed
local notation "color" => A.extendedSide mark fixed

theorem extended_bipartite (x y : U) (adj : (T).Adj x y) : color (orbitOf B y) = !(color (orbitOf B x)) := by
  rcases x with x | p <;> rcases y with y | q
  · exact A.edge_switches_side ((Leaves.same_adjacency _).mp adj)
  · change false = !(A.side (orbitOf a x))
    have here := (Leaves.adjacent_leaf _).mp adj
    rw [← here,A.leafSite_side]
    rfl
  · change A.side (orbitOf a y) = !false
    have here := (Leaves.leaf_adjacent _).mp adj
    rw [← here,A.leafSite_side]
    rfl
  · exact (Leaves.not_adjacent_leaves _ adj).elim

theorem extended_finite_vertices [Fintype I] : FiniteOrbits B := by
  classical
  let _ : Fintype (A.Missing mark) := by unfold Missing; infer_instance
  exact Leaves.finite_vertices a _ _ (A.leafOfMark mark) (A.leaf_orbit mark) A.vertices

theorem extended_finite_edges [Fintype I] : FiniteEdgeOrbits B := by
  classical
  let _ : Fintype (A.Missing mark) := by unfold Missing; infer_instance
  exact Leaves.finite_edges a _ _ (A.leafOfMark mark) (A.leaf_orbit mark) A.edges

theorem extended_no_inversion : NoInversion B :=
  Leaves.no_inversion _ _ A.no

theorem extended_no_global_fixed (moves : ¬ ∃ v, ∀ g, a.act g v = v) : ¬ ∃ v, ∀ g, (B).act g v = v :=
  Leaves.no_global_fixed a _ _ moves

noncomputable def markerVertex (i : I) : U := by
  classical
  exact if h : ∃ v, A.side (orbitOf a v) = false ∧ a.act (mark i) v = v
    then .inl h.choose else .inr (A.leafOfMark mark ⟨i,fun v side keep => h ⟨v,side,keep⟩⟩)

theorem markerVertex_leaf (i : A.Missing mark) :
    A.markerVertex mark i.val = .inr (A.leafOfMark mark i) := by
  classical
  have no : ¬ ∃ v, A.side (orbitOf a v) = false ∧ a.act (mark i.val) v = v := by
    rintro ⟨v,side,keep⟩
    exact i.property v side keep
  rw [markerVertex,dite_eq_right no]
  exact congrArg (fun j : A.Missing mark => Sum.inr (A.leafOfMark mark j)) (Subtype.ext rfl)

theorem markerVertex_cyclic (i : I) : color (orbitOf B (A.markerVertex mark i)) = false := by
  classical
  unfold markerVertex
  split
  · rename_i h
    exact h.choose_spec.1
  · rfl

variable (live : ∀ i, mark i ≠ 1)
variable (cyclic : ∀ x : G, x ≠ 1 → IsCyclic (Cyclic x))
variable (tf : ∀ x : G, IsOfFinOrder x → x = 1)

include live cyclic tf in
theorem markerVertex_fixed (i : I) : (B).act (mark i) (A.markerVertex mark i) = A.markerVertex mark i := by
  classical
  unfold markerVertex
  split
  · rename_i h
    exact congrArg Sum.inl h.choose_spec.2
  · rename_i no
    let j : A.Missing mark := ⟨i,fun v side keep => no ⟨v,side,keep⟩⟩
    let p := A.leafOfMark mark j
    change Sum.inr (mark i • p) = Sum.inr p
    apply congrArg Sum.inr
    have belongs : mark i ∈ p.val := Subgroup.mem_centralizer_singleton_iff.mpr (Commute.refl (mark i))
    have stable : mark i ∈ MulAction.stabilizer G p := by
      rw [A.leaf_stabilizer mark live cyclic tf]
      exact belongs
    exact stable

include tf in
private theorem cyclic_int_equiv (H : Subgroup G) (isCyclic : IsCyclic H)
    (nontrivial : ∃ h : H, h ≠ 1) : Nonempty (Multiplicative ℤ ≃* H) := by
  obtain ⟨u,span⟩ := isCyclic_iff_exists_zpowers_eq_top.mp isCyclic
  have neq : u ≠ 1 := by
    intro unit
    obtain ⟨h,ne⟩ := nontrivial
    exact ne (Subgroup.mem_bot.mp (by
      rw [← Subgroup.zpowers_one_eq_bot,← unit,span]
      trivial))
  have infinite : ¬ IsOfFinOrder u := by
    intro tor
    obtain ⟨n,pos,eq⟩ := tor.exists_pow_eq_one
    exact neq (Subtype.ext (tf _ (isOfFinOrder_iff_pow_eq_one.mpr ⟨n,pos,congrArg Subtype.val eq⟩)))
  let f := zpowersHom H u
  refine ⟨MulEquiv.ofBijective f ⟨?_,?_⟩⟩
  · intro a b e
    exact congrArg Multiplicative.ofAdd (injective_zpow_iff_not_isOfFinOrder.mpr infinite e)
  · intro x
    obtain ⟨n,h⟩ := Subgroup.mem_zpowers_iff.mp (show x ∈ Subgroup.zpowers u by rw [span]; trivial)
    exact ⟨Multiplicative.ofAdd n,h⟩

include live cyclic tf in
private theorem leaf_infinite_cyclic (p : A.MarkedLeaf mark) :
    Nonempty (Multiplicative ℤ ≃* p.val) := by
  obtain ⟨i,g,eq⟩ := p.property
  rw [eq,WellNestedWordProblem.RelativeSurfaceMaps.CyclicDirections.centralizer_conj]
  let z := (MulAut.conj g) (mark i.val)
  have non : z ≠ 1 := fun h => live i.val ((MulAut.conj g).injective (h.trans (map_one _).symm))
  refine cyclic_int_equiv tf _ (cyclic z non) ⟨⟨z,Subgroup.mem_centralizer_singleton_iff.mpr (Commute.refl z)⟩,?_⟩
  exact fun h => non (congrArg Subtype.val h)

include live cyclic tf in
theorem extended_center_group (v : U) (center : color (orbitOf B v) = false) :
    Nonempty (Multiplicative ℤ ≃* Fix B v) := by
  rcases v with x | p
  · rw [Leaves.fix_old]
    let c : A.Center := ⟨orbitOf a x,center⟩
    let e := MulEquiv.ofBijective (toHome A.domain x)
      ⟨toHome_injective A.domain x,toHome_surjective A.domain x⟩
    have span : IsCyclic (Fix a (A.domain.point c.val)) :=
      isCyclic_iff_exists_zpowers_eq_top.mpr ⟨A.root c,eq_top_iff.mpr (fun h _ => A.full c h)⟩
    have non : A.root c ≠ 1 := by
      intro eq
      apply A.infinite c
      have z := congrArg (fun x : Fix a (A.domain.point c.val) => (x : G)) eq
      change (A.root c : G) = 1 at z
      rw [z]
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨1,by decide,one_pow 1⟩
    obtain ⟨f⟩ := cyclic_int_equiv tf _ span ⟨_,non⟩
    exact ⟨f.trans e.symm⟩
  · rw [Leaves.fix_leaf,A.leaf_stabilizer mark live cyclic tf]
    exact A.leaf_infinite_cyclic mark live cyclic tf p

include live cyclic tf in
theorem extended_edge_group (e : Edge T) : Nonempty (Multiplicative ℤ ≃* Rim (a := B) e) := by
  obtain ⟨x|p,y|q,adj⟩ := e
  · change Nonempty (Multiplicative ℤ ≃* (Fix B (.inl x) ⊓ Fix B (.inl y) : Subgroup G))
    rw [Leaves.fix_old,Leaves.fix_old]
    exact atlas_edge_cyclic A tf ⟨x,y,(Leaves.same_adjacency _).mp adj⟩
  · have here := (Leaves.adjacent_leaf _).mp adj
    subst x
    rw [show Rim (a := B) ⟨.inl (A.leafSite mark fixed q),.inr q,adj⟩ =
      MulAction.stabilizer G q from Leaves.new_rim _ _ q,A.leaf_stabilizer mark live cyclic tf]
    exact A.leaf_infinite_cyclic mark live cyclic tf q
  · have here := (Leaves.leaf_adjacent _).mp adj
    subst y
    rw [show Rim (a := B) ⟨.inr p,.inl (A.leafSite mark fixed p),adj⟩ =
      MulAction.stabilizer G p from
        (inf_comm _ _).trans (Leaves.new_rim _ _ p),A.leaf_stabilizer mark live cyclic tf]
    exact A.leaf_infinite_cyclic mark live cyclic tf p
  · exact (Leaves.not_adjacent_leaves _ adj).elim

end WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree.Atlas

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree.Atlas.extended_edge_group
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree.Atlas.markerVertex_fixed

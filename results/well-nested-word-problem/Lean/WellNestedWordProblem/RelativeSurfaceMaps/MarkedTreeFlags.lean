import WellNestedWordProblem.RelativeSurfaceMaps.MarkedTreeAction
import WellNestedWordProblem.RelativeSurfaceMaps.PeripheralFlags
import WellNestedWordProblem.RelativeSurfaceMaps.AtlasFromCyclicAction
import WellNestedWordProblem.RelativeSurfaceMaps.GlobalPeripheralCriterion
import WNBassPrunedTerminal

/-! The completed tree carries the separately labeled original
peripheral flags. A cyclic vertex has two distinct incidences when
both ordinary edges and peripheral flags are counted. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree.Atlas

open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WellNestedWordProblem.BassSerre WNPlane.FreeFactors
open WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut
open WellNestedWordProblem.RelativeSurfaceMaps.InducedTrees WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies WellNestedWordProblem.RelativeSurfaceMaps.PeripheralFlags
attribute [local instance] WNPlane.projectInstance

variable {G V I : Type} [Group G] {t : Rooted V} {a : Action G V t}
variable (A : Atlas a) (mark : I → G) (fixed : ∀ i, ∃ v, a.act (mark i) v = v)
variable (live : ∀ i, mark i ≠ 1) (cyclic : ∀ x : G, x ≠ 1 → IsCyclic (Cyclic x))
variable (tf : ∀ x : G, IsOfFinOrder x → x = 1)

local notation "U" => A.ExtendedVertex mark
local notation "T" => A.extendedTree mark fixed
local notation "B" => A.extendedAction mark fixed
local notation "color" => A.extendedSide mark fixed

noncomputable abbrev markedSite :=
  site mark B (A.markerVertex mark) (A.markerVertex_fixed mark fixed live cyclic tf)

theorem markedSite_move (g : G) (p : Flag mark) :
    (A.markedSite mark fixed live cyclic tf) (g • p) = (B).act g ((A.markedSite mark fixed live cyclic tf) p) :=
  site_move mark B (A.markerVertex mark) (A.markerVertex_fixed mark fixed live cyclic tf) g p

theorem markedSite_side (p : Flag mark) :
    color (orbitOf B ((A.markedSite mark fixed live cyclic tf) p)) = false := by
  obtain ⟨g,eq⟩ := from_base mark p
  rw [← eq,A.markedSite_move,orbit_act]
  change color (orbitOf B (site mark B (A.markerVertex mark)
    (A.markerVertex_fixed mark fixed live cyclic tf) (base mark p.1))) = false
  rw [site_base]
  exact A.markerVertex_cyclic mark fixed p.1

private theorem star_of_two_neighbors {V' : Type} {s : Rooted V'} (F : V' → Type)
    {v x y : V'} (ne : x ≠ y) (left : s.Adj v x) (right : s.Adj v y) :
    Nontrivial (VertexStar s F v) := by
  obtain ⟨e,he⟩ := endpoints s left
  obtain ⟨f,hf⟩ := endpoints s right
  have hit {e : Upper s} {x : V'} (h : Ends s e v x) : incident s e v :=
    h.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
  refine ⟨.inl ⟨e,hit he⟩,.inl ⟨f,hit hf⟩,?_⟩
  intro eq
  have eqEdges : e = f :=
    congrArg (fun z : {q : Upper s // incident s q v} => z.val) (Sum.inl.inj eq)
  subst f
  rcases he with ⟨al,ar⟩ | ⟨al,ar⟩ <;> rcases hf with ⟨bl,br⟩ | ⟨bl,br⟩
  · exact ne (ar.symm.trans br)
  · exact (show (WellNestedWordProblem.Geometry.TreeSplitting.graph s).Adj v y from right).ne (al.symm.trans bl)
  · exact (show (WellNestedWordProblem.Geometry.TreeSplitting.graph s).Adj v x from left).ne (bl.symm.trans al)
  · exact ne (al.symm.trans bl)

/-- At every new leaf, a translated original flag supplements its
unique ordinary edge. At old cyclic vertices there are two old edges. -/
theorem extended_cyclic_flags (leafless : ∀ v, ¬ Pruning.Terminal t v)
    (v : U) (_ : color (orbitOf B v) = false) :
    Nontrivial (VertexStar T (VertexPeripherals (A.markedSite mark fixed live cyclic tf)) v) := by
  rcases v with v | p
  · obtain ⟨x,y,ne,left,right⟩ := Pruning.branch v (leafless v)
    exact star_of_two_neighbors _ (fun h => ne (Sum.inl.inj h)) ((Leaves.same_adjacency _).mpr left)
      ((Leaves.same_adjacency _).mpr right)
  · obtain ⟨i,g,eq⟩ := A.leaf_orbit mark p
    let upper : Upper T := ⟨.inr p,by
      intro h
      change Sum.inr p = Sum.inl t.root at h
      cases h⟩
    let q : Flag mark := g • base mark i.val
    have site_q : (A.markedSite mark fixed live cyclic tf) q = .inr p := by
      change (A.markedSite mark fixed live cyclic tf) (g • base mark i.val) = _
      rw [A.markedSite_move]
      change (B).act g (site mark B (A.markerVertex mark)
        (A.markerVertex_fixed mark fixed live cyclic tf) (base mark i.val)) = _
      rw [site_base,A.markerVertex_leaf mark i]
      exact congrArg Sum.inr eq
    exact ⟨.inl ⟨upper,Or.inl rfl⟩,.inr ⟨q,site_q⟩,by intro h; cases h⟩

include live cyclic tf in
theorem extended_centers_distinct (distinct : A.DistinctCenters)
    (x y : U) (xside : color (orbitOf B x) = false) (yside : color (orbitOf B y) = false)
    (g : G) (gn : g ≠ 1) (atX : (B).act g x = x) (atY : (B).act g y = y) : x = y := by
  have mem (p : A.MarkedLeaf mark) (h : g • p = p) : g ∈ p.val := by
    rw [← A.leaf_stabilizer mark live cyclic tf]
    exact h
  rcases x with x | p <;> rcases y with y | q
  · exact congrArg Sum.inl (distinct x y xside yside g gn (Sum.inl.inj atX) (Sum.inl.inj atY))
  · exact (A.leaf_avoids_old_center mark fixed distinct q gn (mem q (Sum.inr.inj atY))
      xside (Sum.inl.inj atX)).elim
  · exact (A.leaf_avoids_old_center mark fixed distinct p gn (mem p (Sum.inr.inj atX))
      yside (Sum.inl.inj atY)).elim
  · refine congrArg Sum.inr (Subtype.ext ?_)
    exact (A.leaf_eq_centralizer mark live cyclic p gn (mem p (Sum.inr.inj atX))).trans
      (A.leaf_eq_centralizer mark live cyclic q gn (mem q (Sum.inr.inj atY))).symm

theorem extended_noncyclic (nonabelian : ∀ o : A.Old, ¬ IsMulCommutative (Fix a (A.domain.point o.val)))
    (v : U) (notCenter : ¬ color (orbitOf B v) = false) : ¬ IsCyclic (Fix B v) := by
  rcases v with x | p
  · rw [Leaves.fix_old]
    intro h
    let o : A.Old := ⟨orbitOf a x,Bool.eq_true_of_not_eq_false notCenter⟩
    let _ : IsCyclic (Fix a (A.domain.point o.val)) :=
      isCyclic_of_surjective (toHome A.domain x) (toHome_surjective A.domain x)
    let _ : CommGroup (Fix a (A.domain.point o.val)) := IsCyclic.commGroup
    exact nonabelian o inferInstance
  · exact (notCenter rfl).elim

include live cyclic tf in
theorem extended_atlas [Fintype I] (distinct : A.DistinctCenters) :
    ∃ R : Atlas B, R.side = color ∧ R.DistinctCenters := by
  obtain ⟨R,eq⟩ := Atlas.of_cyclic_action B color (A.extended_bipartite mark fixed)
    (A.extended_finite_vertices mark fixed) (A.extended_finite_edges mark fixed)
    (A.extended_no_inversion mark fixed) tf (A.extended_edge_group mark fixed live cyclic tf)
    (A.extended_center_group mark fixed live cyclic tf)
  refine ⟨R,eq,?_⟩
  unfold DistinctCenters
  rw [eq]
  exact A.extended_centers_distinct mark fixed live cyclic tf distinct

end WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree.Atlas

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree.Atlas.extended_cyclic_flags
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree.Atlas.extended_atlas

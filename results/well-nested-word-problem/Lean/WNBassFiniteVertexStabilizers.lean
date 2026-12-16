/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache-2.0. See licenses/LICENSE-TauCeti.
Adapted from TauCeti/GroupTheory/GTree/VertexStabilizer.lean at
2843bb3f0450e701334fe1dddc734c847d207883, for actions with finite edge orbits. Local declaration names have been changed.
-/
import WNBassStabilizerGeneration
import WNExternalTauFiniteClosure
import WellNestedWordProblem.RelativeSurfaceMaps.RefinedEdgeGroups
import WNBassGeometricPorts

namespace WellNestedWordProblem.BassSerre

open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WNPlane.FreeFactors
attribute [local instance] WNPlane.projectInstance

variable {G V : Type} [Group G] [Group.FG G] {t : Rooted V}

/-- A finitely generated group acting without inversions on a tree with
finitely many edge orbits and finitely generated edge stabilizers has
finitely generated vertex stabilizers. -/
theorem fg_fix_of_finite_edge_orbits (a : Action G V t) (no : NoInversion a)
    (edges : FiniteEdgeOrbits a) (edgeFG : ∀ e : Edge t, Group.FG (Rim (a := a) e))
    (v : V) : Group.FG (Fix a v) := by
  classical
  let _ : Finite (EdgeClass a) := finite_edge_classes edges
  let d := connectedDomain a
  let e (i : EdgeClass a) := representative d i
  let letters := (⋃ q, (Fix a (d.point q) : Set G)) ∪ Set.range (generator d)
  have generatesAll : Subgroup.closure letters = ⊤ :=
    generates d _ (fun q g => Subgroup.subset_closure (Or.inl (Set.mem_iUnion.mpr ⟨q,g.property⟩)))
      (fun q _ => Subgroup.subset_closure (Or.inr ⟨q,rfl⟩))
  obtain ⟨U, subset, finite, generatesU⟩ :=
    WNExternal.TauCeti.exists_finite_subset_le_closure
      (Group.fg_def.mp (inferInstance : Group.FG G)) generatesAll.ge
  let L (i : EdgeClass a) := ((Fix a (d.point (orbitOf a (e i).src))).subtype.comp (leftRim d (e i))).range
  let R (i : EdgeClass a) := ((Fix a (d.point (orbitOf a (e i).dst))).subtype.comp (rightRim d (e i))).range
  let outgoing (q : Orbit a) := {i : EdgeClass a // orbitOf a (e i).src = q}
  let incoming (q : Orbit a) := {i : EdgeClass a // orbitOf a (e i).dst = q}
  let K (q : Orbit a) :=
    Subgroup.closure (U ∩ (Fix a (d.point q) : Set G)) ⊔
      (⨆ i : outgoing q, L i.val) ⊔ (⨆ i : incoming q, R i.val)
  have lInside (i : EdgeClass a) : L i ≤ Fix a (d.point (orbitOf a (e i).src)) := by
    rintro _ ⟨x,rfl⟩
    exact (leftRim d (e i) x).property
  have rInside (i : EdgeClass a) : R i ≤ Fix a (d.point (orbitOf a (e i).dst)) := by
    rintro _ ⟨x,rfl⟩
    exact (rightRim d (e i) x).property
  have inside (q : Orbit a) : K q ≤ Fix a (d.point q) := by
    refine sup_le (sup_le (Subgroup.closure_le _ |>.mpr Set.inter_subset_right) ?_) ?_
    · exact iSup_le (fun i => by simpa only [i.property] using lInside i.val)
    · exact iSup_le (fun i => by simpa only [i.property] using rInside i.val)
  have leftPort (i : EdgeClass a) : L i ≤ K (orbitOf a (e i).src) :=
    (le_iSup (fun j : outgoing (orbitOf a (e i).src) => L j.val) ⟨i,rfl⟩).trans
      (le_sup_right.trans le_sup_left)
  have rightPort (i : EdgeClass a) : R i ≤ K (orbitOf a (e i).dst) :=
    (le_iSup (fun j : incoming (orbitOf a (e i).dst) => R j.val) ⟨i,rfl⟩).trans le_sup_right
  have generate : Subgroup.closure ((⋃ q, (K q : Set G)) ∪ Set.range (generator d)) = ⊤ := by
    refine top_unique (generatesU.trans (Subgroup.closure_mono ?_))
    intro u hu
    rcases subset hu with vertices | transports
    · obtain ⟨q,hq⟩ := Set.mem_iUnion.mp vertices
      have contained : Subgroup.closure (U ∩ (Fix a (d.point q) : Set G)) ≤ K q :=
        le_sup_left.trans le_sup_left
      exact Or.inl (Set.mem_iUnion.mpr ⟨q, contained (Subgroup.subset_closure ⟨hu,hq⟩)⟩)
    · exact Or.inr transports
  let q := orbitOf a v
  have equality := eq_fix_of_closure_eq_top d K inside no
    (fun i r => leftPort i ⟨r,rfl⟩) (fun i r => rightPort i ⟨r,rfl⟩) generate q
  have fgRange {H : Type} [Group H] [Group.FG H] (f : H →* G) : f.range.FG :=
    (Group.fg_iff_subgroup_fg _).mp (Group.fg_of_surjective (f := f.rangeRestrict) f.rangeRestrict_surjective)
  have finitelyGenerated : (K q).FG := by
    refine Subgroup.FG.sup (Subgroup.FG.sup ?_ ?_) ?_
    · exact (Subgroup.fg_iff _).mpr ⟨_,rfl,finite.inter_of_left _⟩
    · apply Subgroup.FG.iSup
      intro i
      let _ := edgeFG (e i.val)
      exact fgRange _
    · apply Subgroup.FG.iSup
      intro i
      let _ := edgeFG (e i.val)
      exact fgRange _
  let _ : Group.FG (Fix a (d.point q)) :=
    (Group.fg_iff_subgroup_fg _).mpr (equality ▸ finitelyGenerated)
  let iso := MulEquiv.ofBijective (toHome d v)
    ⟨WellNestedWordProblem.RelativeSurfaceMaps.InducedTrees.toHome_injective d v, WellNestedWordProblem.RelativeSurfaceMaps.InducedTrees.toHome_surjective d v⟩
  exact Group.fg_of_surjective (f := iso.symm.toMonoidHom) iso.symm.surjective

theorem fg_fix_of_cyclic_edges (a : Action G V t) (no : NoInversion a)
    (edges : FiniteEdgeOrbits a)
    (cyclic : ∀ x y, t.Adj x y → IsCyclic (Fix a x ⊓ Fix a y : Subgroup G))
    (v : V) : Group.FG (Fix a v) := by
  apply fg_fix_of_finite_edge_orbits a no edges _ v
  intro e
  obtain ⟨z,gen⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (cyclic _ _ e.edge)
  exact Group.fg_iff.mpr ⟨{z}, (Subgroup.zpowers_eq_closure z).symm.trans gen, Set.finite_singleton z⟩

end WellNestedWordProblem.BassSerre

#print axioms WellNestedWordProblem.BassSerre.fg_fix_of_finite_edge_orbits
#print axioms WellNestedWordProblem.BassSerre.fg_fix_of_cyclic_edges

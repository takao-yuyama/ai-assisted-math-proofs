import WellNestedWordProblem.RelativeSurfaceMaps.CleanTreeStars
import WNGraphPairTreeFlagActions
import WNGeometryTorsionFreeCyclic
import WNGraphPairFreeProductBasis
import WNBassVertexBasis
import Mathlib.GroupTheory.Schreier

/-! Restricting a tree action to a finite-index subgroup gives the
quotient tree data and cyclic stabilizers needed by the replacement. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.CoverPorts

open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WellNestedWordProblem.BassSerre WNPlane.FreeFactors
open WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut
attribute [local instance] WNPlane.projectInstance

noncomputable section

variable {G V : Type} [Group G] {T : Rooted V} (a : Action G V T) (M : Subgroup G)

theorem cover_finite_vertex_orbits [M.FiniteIndex] [Finite (Orbit a)] :
    Finite (Orbit (coverAction a M)) := by
  let _ := WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.vertexMulAction a
  let _ : Finite (MulAction.orbitRel.Quotient G V) :=
    Finite.of_equiv (Orbit a) (WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.vertexClasses a).symm
  have restricted : Finite (MulAction.orbitRel.Quotient M V) :=
    M.finite_quotient_of_finite_quotient_of_index_ne_zero (Subgroup.index_ne_zero_of_finite (H := M))
  exact @Finite.of_equiv _ _ restricted (WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.vertexClasses (coverAction a M))

theorem cover_moved_edge (g : M) (e : Upper T) :
    moveEdge (coverAction a M) g e = moveEdge a (g : G) e :=
  ends_unique T
    (show Ends T (moveEdge (coverAction a M) g e) (a.act g e.val) (a.act g (T.parent e.val)) from
      moveEdge_spec (coverAction a M) g e)
    (moveEdge_spec a (g : G) e)

theorem cover_finite_edge_orbits [M.FiniteIndex] (finite : FiniteEdgeOrbits a) :
    FiniteEdgeOrbits (coverAction a M) := by
  classical
  let _ := edgeAction a
  obtain ⟨l, covers⟩ := finite
  let _ : Finite (MulAction.orbitRel.Quotient G (Upper T)) := WNPlane.finite_of_list
    (l.map fun e => ⟦e⟧) (by
      intro q
      obtain ⟨e, rfl⟩ := Quotient.exists_rep q
      obtain ⟨u, inList, g, hit⟩ := covers e
      exact List.mem_map.mpr ⟨u, inList, (Quotient.sound (MulAction.orbitRel_apply.mpr
        ⟨g, show g • u = e from hit⟩)).symm⟩)
  let _ : Finite (MulAction.orbitRel.Quotient M (Upper T)) :=
    M.finite_quotient_of_finite_quotient_of_index_ne_zero (Subgroup.index_ne_zero_of_finite (H := M))
  let Q := MulAction.orbitRel.Quotient M (Upper T)
  let _ : Fintype Q := Fintype.ofFinite Q
  refine ⟨(Finset.univ.toList : List Q).map Quotient.out, ?_⟩
  intro e
  let q : Q := ⟦e⟧
  have orbit : e ∈ MulAction.orbit M q.out := MulAction.orbitRel_apply.mp
    (Quotient.exact q.out_eq.symm)
  obtain ⟨g, hit⟩ := orbit
  change moveEdge a (g : G) q.out = e at hit
  exact ⟨q.out, List.mem_map.mpr ⟨q, by simp, rfl⟩, g, (cover_moved_edge a M g q.out).trans hit⟩

/-- The two vertex conditions defining an edge stabilizer are
unchanged when interpreted in the covering subgroup. -/
def coverRim (e : Edge T) :
    Rim (a := coverAction a M) e ≃* M.comap (Rim (a := a) e).subtype where
  toFun h := ⟨⟨(h.val : G), h.property⟩, h.val.property⟩
  invFun h := ⟨⟨(h.val : G), h.property⟩, h.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem cover_cyclic_rim [M.FiniteIndex] (e : Edge T)
    (z : Rim (a := a) e) (spans : ∀ h : Rim (a := a) e, ∃ n : ℤ, z ^ n = h)
    (live : ¬ IsOfFinOrder (z : G)) :
    ∃ b : Rim (a := coverAction a M) e,
      (∀ h : Rim (a := coverAction a M) e, ∃ n : ℤ, b ^ n = h) ∧
        ¬ IsOfFinOrder (b : M) := by
  let K := Rim (a := a) e
  let U := M.comap K.subtype
  let _ : IsCyclic K := isCyclic_iff_exists_zpowers_eq_top.mpr
    ⟨z, eq_top_iff.mpr (fun h _ => spans h)⟩
  let _ : IsCyclic U := inferInstance
  let f := coverRim a M e
  let _ : IsCyclic (Rim (a := coverAction a M) e) := isCyclic_of_injective f.toMonoidHom f.injective
  obtain ⟨b, generation⟩ := IsCyclic.exists_generator (α := Rim (a := coverAction a M) e)
  obtain ⟨n, pos, _, member⟩ :=
    U.exists_pow_mem_of_index_ne_zero (Subgroup.index_ne_zero_of_finite (H := U)) z
  let v := f.symm ⟨z ^ n, member⟩
  have read : ((v.val : M) : G) = (z : G) ^ n := rfl
  obtain ⟨j, powered⟩ := Subgroup.mem_zpowers_iff.mp (generation v)
  refine ⟨b, fun h => Subgroup.mem_zpowers_iff.mp (generation h), ?_⟩
  intro tor
  have torV : IsOfFinOrder (v.val : M) := by
    rw [← powered, Subgroup.coe_zpow]
    exact tor.zpow
  obtain ⟨m, positive, eq⟩ := torV.exists_pow_eq_one
  have power : ((z : G) ^ n) ^ m = 1 := by
    simpa only [Subgroup.coe_pow, Subgroup.coe_one, read] using
      congrArg (fun k : M => (k : G)) eq
  exact live ((isOfFinOrder_iff_pow_eq_one.mpr ⟨m, positive, power⟩).of_pow pos.ne')

def coverFixInclusion (v : V) : Fix (coverAction a M) v →* Fix a v where
  toFun h := ⟨h.val.val, h.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem cover_fix_cyclic (v : V) (cyclic : IsCyclic (Fix a v)) :
    IsCyclic (Fix (coverAction a M) v) := by
  let _ := cyclic
  exact isCyclic_of_injective (coverFixInclusion a M v)
    (fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun h : Fix a v => (h : G)) e)))


def coverOrbit (q : Orbit (coverAction a M)) : Orbit a :=
  Quotient.lift (s := (coverAction a M).orbit) (orbitOf a) (by
    intro u v h
    obtain ⟨g, hit⟩ := h
    exact Quotient.sound (show a.orbit.r u v from ⟨(g : G), hit⟩)) q

@[simp] theorem cover_orbitOf (v : V) :
    coverOrbit a M (orbitOf (coverAction a M) v) = orbitOf a v := rfl

def coverFix (v : V) :
    Fix (coverAction a M) v ≃* M.comap (Fix a v).subtype where
  toFun h := ⟨⟨(h.val : G), h.property⟩, h.val.property⟩
  invFun h := ⟨⟨(h.val : G), h.property⟩, h.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- A finite-index subgroup of a noncyclic torsion-free vertex
group stays noncyclic. -/
theorem cover_fix_noncyclic [M.FiniteIndex] [IsMulTorsionFree G] (v : V)
    (noncyclic : ¬ IsCyclic (Fix a v)) : ¬ IsCyclic (Fix (coverAction a M) v) := by
  intro cyclic
  let _ := cyclic
  let U := M.comap (Fix a v).subtype
  let f := coverFix a M v
  let _ : IsCyclic U := isCyclic_of_surjective f.toMonoidHom f.surjective
  let _ : Group.IsVirtuallyCyclic (Fix a v) := ⟨⟨U, inferInstance, inferInstance⟩⟩
  apply noncyclic
  apply WellNestedWordProblem.Geometry.CyclicStabilizers.torsionfree_cyclic
  intro h tor
  by_contra ne
  exact not_isOfFinOrder_of_isMulTorsionFree (fun zero : (h : G) = 1 => ne (Subtype.ext zero))
    (by
      obtain ⟨n, pos, eq⟩ := tor.exists_pow_eq_one
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, pos,
        congrArg (fun k : Fix a v => (k : G)) eq⟩)

/-- A finite free basis of an original vertex supplies a finite free
basis of every based lift under a finite-index restriction. -/
theorem cover_vertex_finite_basis [M.FiniteIndex] {W : Type} [Finite W] (v : V)
    (basis : FreeGroup W ≃* Fix a v) :
    ∃ (X : Type) (_ : Fintype X), Nonempty (Fix (coverAction a M) v ≃* FreeGroup X) := by
  classical
  let _ := Fintype.ofFinite W
  let U := M.comap ((Fix a v).subtype.comp basis.toMonoidHom)
  let _ : Group.FG U := inferInstance
  let f := IsFreeGroup.toFreeGroup U
  let X := IsFreeGroup.Generators U
  let _ : Finite X := WellNestedWordProblem.GraphPair.Whitehead.finite_basis_of_fg f
  exact ⟨X, Fintype.ofFinite X, ⟨(coverFixBasis M basis).trans f⟩⟩


theorem nontrivial_free_basis {K E : Type} [Group K] (basis : K ≃* FreeGroup E)
    (noncyclic : ¬IsCyclic K) : Nontrivial E := by
  rcases subsingleton_or_nontrivial E with small | many
  · let _ := WellNestedWordProblem.BassSerre.CyclicVertex.cyclic_on_subsingleton (X := E)
    exact (noncyclic (isCyclic_of_surjective basis.symm.toMonoidHom basis.symm.surjective)).elim
  · exact many

/-- Move the chosen free basis from a vertex representative to an
arbitrary vertex of its orbit. -/
def vertexBasisAt (d : Domain a) {X : Orbit a → Type}
    (basis : ∀ o, Fix a (d.point o) ≃* FreeGroup (X o)) (v : V) :
    Fix a v ≃* FreeGroup (X (orbitOf a v)) := by
  letI := WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.vertexMulAction a
  let moved : Fix a (d.point (orbitOf a v)) ≃* Fix a v :=
    MulAction.stabilizerEquivStabilizer (locates d v).symm
  exact moved.symm.trans (basis _)

end

end WellNestedWordProblem.RelativeSurfaceMaps.CoverPorts

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.CoverPorts.cover_finite_vertex_orbits
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.CoverPorts.cover_finite_edge_orbits
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.CoverPorts.cover_cyclic_rim

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.CoverPorts.cover_fix_noncyclic
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.CoverPorts.cover_vertex_finite_basis

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.CoverPorts.nontrivial_free_basis

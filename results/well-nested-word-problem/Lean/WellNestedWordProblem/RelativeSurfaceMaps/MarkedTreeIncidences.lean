import WellNestedWordProblem.RelativeSurfaceMaps.MarkedTreeAction
import WellNestedWordProblem.RelativeSurfaceMaps.LocalMarkedPairs
import WNBassGermCoverage

/-! Upon completing the peripheral vertices, every original local
mark is carried by an actual incident edge. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree.Atlas

open MullerSchupp.GroupTree WellNestedWordProblem.BassSerre WellNestedWordProblem.BassSerre.CyclicVertex WNPlane.FreeFactors
open WellNestedWordProblem.Geometry.TreeSplitting
attribute [local instance] WNPlane.projectInstance

variable {G V I : Type} [Group G] {t : Rooted V} {a : Action G V t}
variable (A : Atlas a) (mark : I → G) (fixed : ∀ i, ∃ v, a.act (mark i) v = v)
variable (live : ∀ i, mark i ≠ 1)
variable (cyclic : ∀ x : G, x ≠ 1 → IsCyclic (Cyclic x))
variable (tf : ∀ x : G, IsOfFinOrder x → x = 1)

local notation "U" => A.ExtendedVertex mark
local notation "T" => A.extendedTree mark fixed
local notation "B" => A.extendedAction mark fixed

include live cyclic tf in
/-- A mark fixing an old noncyclic vertex also fixes a neighbor of that
vertex in the completed tree. -/
theorem marker_incident (i : I) (v : V) (old : A.side (orbitOf a v) = true)
    (atV : a.act (mark i) v = v) :
    ∃ w : U, (T).Adj (.inl v) w ∧ (B).act (mark i) w = w := by
  classical
  by_cases existsCenter : ∃ c, A.side (orbitOf a c) = false ∧ a.act (mark i) c = c
  · obtain ⟨c,side,atC⟩ := existsCenter
    have different : v ≠ c := fun h => by subst c; simp only [old,Bool.true_eq_false] at side
    obtain ⟨w,edge,atW⟩ := fixed_edge_of_two a (mark i) different atV atC
    exact ⟨.inl w,(Leaves.same_adjacency _).mpr edge,congrArg Sum.inl atW⟩
  · let missing : A.Missing mark := ⟨i,fun c side hit => existsCenter ⟨c,side,hit⟩⟩
    let p := A.leafOfMark mark missing
    have belongs : mark i ∈ p.val :=
      Subgroup.mem_centralizer_singleton_iff.mpr (Commute.refl (mark i))
    have here := (A.leaf_fixed_site mark fixed p).exists.choose_spec (mark i) belongs
    have atSite : A.leafSite mark fixed p = v :=
      A.only_fixed_without_center atV missing.property (A.leafSite mark fixed p) here
    have hold := A.markerVertex_fixed mark fixed live cyclic tf i
    change (B).act (mark i) (A.markerVertex mark missing.val) = A.markerVertex mark missing.val at hold
    rw [A.markerVertex_leaf mark missing] at hold
    exact ⟨.inr p,(Leaves.adjacent_leaf _).mpr atSite,hold⟩

end WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree.Atlas

namespace WellNestedWordProblem.RelativeSurfaceMaps.InducedTrees

open MullerSchupp.GroupTree WellNestedWordProblem.BassSerre WellNestedWordProblem.BassSerre.CyclicVertex WNPlane.FreeFactors
open WellNestedWordProblem.RelativeSurfaceMaps.Refinement WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree
attribute [local instance] WNPlane.projectInstance

variable {E I : Type}
variable {D : CyclicDecomposition E 0} {mark : I → FreeGroup E}
variable (sites : MarkSites D mark) (s : Star D)
variable (fixed : ∀ i, ∃ v, D.act.act (mark i) v = v)
variable (live : ∀ i, mark i ≠ 1)
variable (cyclic : ∀ x : FreeGroup E, x ≠ 1 → IsCyclic (Atlas.Cyclic x))
variable (tf : ∀ x : FreeGroup E, IsOfFinOrder x → x = 1)

local notation "A" => D.atlas
local notation "d" => D.atlas.domain
local notation "B" => D.atlas.extendedAction mark fixed
local notation "T" => D.atlas.extendedTree mark fixed
local notation "homeV" => D.atlas.domain.point s.orbit

private theorem cast_home_coe {p q : Orbit D.act} (h : p = q) (x : Fix D.act ((d).point p)) :
    ((cast (congrArg (fun o : Orbit D.act => (Fix D.act ((d).point o) : Type)) h) x :
      Fix D.act ((d).point q)) : FreeGroup E) = (x : FreeGroup E) := by
  subst q
  rfl

include live cyclic tf in
/-- The old star labels, including the original marks assigned to
the selected orbit, are supported on actual edges at its representative. -/
theorem Star.label_on_extended_edge (j : s.Label sites) :
    ∃ u, (T).Adj (.inl homeV) u ∧ (B).act (s.element sites j : FreeGroup E) u = u := by
  rcases j with p | ⟨i,h⟩
  · let e := germ d s.orbit p
    have touch : D.tree.Adj homeV e.dst := by
      have h := e.edge
      change D.tree.Adj (germ d s.orbit p).src e.dst at h
      rwa [starts] at h
    exact ⟨.inl e.dst,(Leaves.same_adjacency _).mpr touch,
      congrArg Sum.inl (rim_moves d s.orbit (A).gen p)⟩
  · let x := (sites i).val
    let k := (coord d x)⁻¹
    have old : (A).side (orbitOf D.act x) = true := by rw [show orbitOf D.act x = s.orbit from h]; exact s.old
    obtain ⟨u,edge,pin⟩ :=
      (A).marker_incident mark fixed live cyclic tf i x old (sites i).property
    have base : D.act.act k x = homeV := by
      change D.act.act (coord d x)⁻¹ x = homeV
      rw [reverse_location]
      exact congrArg ((d).point) h
    have origin : (B).act k (.inl x) = .inl homeV := congrArg Sum.inl base
    have moved := (B).edge k edge
    rw [origin] at moved
    refine ⟨(B).act k u,moved,?_⟩
    have word : (s.element sites (.inr ⟨i,h⟩) : FreeGroup E) = (MulAut.conj k) (mark i) := by
      change ((cast (congrArg (fun o : Orbit D.act => (Fix D.act ((d).point o) : Type)) h)
        (toHome d x ⟨mark i,(sites i).property⟩) : s.group) : FreeGroup E) = _
      rw [cast_home_coe h]
      change (coord d x)⁻¹ * mark i * coord d x = _
      simp only [k,MulAut.conj_apply,inv_inv]
    rw [word]
    exact Cylinders.conjugate_fixes (a := B) k pin

end WellNestedWordProblem.RelativeSurfaceMaps.InducedTrees

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree.Atlas.marker_incident
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.InducedTrees.Star.label_on_extended_edge

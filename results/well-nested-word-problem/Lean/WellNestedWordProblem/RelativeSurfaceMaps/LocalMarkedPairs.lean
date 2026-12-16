import WellNestedWordProblem.RelativeSurfaceMaps.OneVertexCyclicStep
import WellNestedWordProblem.RelativeSurfaceMaps.LocalPortEllipticity
import WellNestedWordProblem.RelativeSurfaceMaps.RelativePairInheritance
import WellNestedWordProblem.RelativeSurfaceMaps.RelativeGeometricTree

/-! Local markings include all edge incidences and each original
peripheral assigned to the selected orbit. Free indecomposability
passes to these local pairs, and local cyclic splittings give valid steps. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.InducedTrees

open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WellNestedWordProblem.BassSerre WellNestedWordProblem.BassSerre.CyclicVertex WNPlane.FreeFactors
open WellNestedWordProblem.RelativeSurfaceMaps.Refinement WellNestedWordProblem.RelativeSurfaceMaps.CyclicDirections WellNestedWordProblem.GraphPair.Whitehead
open WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree
attribute [local instance] WNPlane.projectInstance

variable {B P : Type} [Fintype B] [DecidableEq B]
variable (S : CyclicDecomposition B 0) (mark : P → FreeGroup B)

local notation "F" => FreeGroup B
local notation "d" => S.atlas.domain

/-- A chosen site for every original peripheral element. -/
abbrev MarkSites := ∀ p, {v : S.V // mark p ∈ Fix S.act v}

structure Star where
  v : S.V
  old : S.atlas.side (orbitOf S.act v) = true

variable {S mark} (sites : MarkSites S mark) (s : Star S)

abbrev Star.orbit : Orbit S.act := orbitOf S.act s.v
abbrev Star.oldOrbit : S.atlas.Old := ⟨s.orbit,s.old⟩
abbrev Star.group := Fix S.act ((d).point s.orbit)

/-- Mark the incident edge groups, followed by the global peripheral
elements assigned to vertices of this orbit. -/
abbrev Star.Label := S.atlas.Port s.oldOrbit ⊕ {p : P // orbitOf S.act (sites p).val = s.orbit}

noncomputable def Star.element : s.Label sites → s.group
  | .inl port => S.atlas.rim s.oldOrbit port
  | .inr ⟨p,h⟩ => cast (congrArg (fun q : Orbit S.act => (Fix S.act ((d).point q) : Type)) h)
      (toHome d (sites p).val ⟨mark p,(sites p).property⟩)

omit [Fintype B] [DecidableEq B] in
private theorem cast_home_val {q q' : Orbit S.act} (h : q = q')
    (x : Fix S.act ((d).point q)) :
    ((cast (congrArg (fun z : Orbit S.act => (Fix S.act ((d).point z) : Type)) h) x :
      Fix S.act ((d).point q')) : F) = (x : F) := by
  subst q'
  rfl

omit [Fintype B] [DecidableEq B] in
private theorem cast_home_zpow {q q' : Orbit S.act} (h : q = q')
    (x : Fix S.act ((d).point q)) (n : ℤ) :
    cast (congrArg (fun z : Orbit S.act => (Fix S.act ((d).point z) : Type)) h) (x ^ n) =
      (cast (congrArg (fun z : Orbit S.act => (Fix S.act ((d).point z) : Type)) h) x :
        Fix S.act ((d).point q')) ^ n := by
  subst q'
  rfl

omit [Fintype B] [DecidableEq B] in
theorem Star.live (live : ∀ p, mark p ≠ 1) (j : s.Label sites) : s.element sites j ≠ 1 := by
  rcases j with p | ⟨p,atSite⟩
  · exact fun eq => S.atlas.live_port s.oldOrbit p (by
      change IsOfFinOrder (S.atlas.rim s.oldOrbit p)
      change S.atlas.rim s.oldOrbit p = 1 at eq
      rw [eq]
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨1,by decide,by rw [one_pow]⟩)
  · intro eq
    apply live p
    have eqF := congrArg (fun x : s.group => (x : F)) eq
    change ((cast (congrArg (fun q : Orbit S.act => (Fix S.act ((d).point q) : Type)) atSite)
      (toHome d (sites p).val ⟨mark p,(sites p).property⟩) : s.group) : F) = 1 at eqF
    rw [cast_home_val atSite] at eqF
    change (coord d (sites p).val)⁻¹ * mark p * coord d (sites p).val = 1 at eqF
    simpa [mul_assoc] using congrArg (fun x : F => coord d (sites p).val * x * (coord d (sites p).val)⁻¹) eqF

omit [Fintype B] [DecidableEq B] in
theorem Star.covered (live : ∀ p, mark p ≠ 1) (j : s.Label sites) :
    direction (s.element sites j : F) ∈ edgeSupport S.act ∨
      ∃ p, direction (s.element sites j : F) = direction (mark p) := by
  rcases j with p | ⟨p,atSite⟩
  · apply Or.inl
    let e := germ d s.orbit p
    let u := S.atlas.rim s.oldOrbit p
    refine ⟨e,u,?_,⟨?_,rim_moves d s.orbit S.atlas.gen p⟩,rfl⟩
    · intro eq
      exact s.live sites live (.inl p) (Subtype.ext eq)
    · change S.act.act (u : F) (germ d s.orbit p).src = (germ d s.orbit p).src
      rw [starts]
      exact u.property
  · refine Or.inr ⟨p,?_⟩
    have eq := cast_home_val atSite (toHome d (sites p).val ⟨mark p,(sites p).property⟩)
    change direction ((cast (congrArg (fun q : Orbit S.act => (Fix S.act ((d).point q) : Type)) atSite)
      (toHome d (sites p).val ⟨mark p,(sites p).property⟩) : s.group) : F) = _
    rw [eq]
    change direction ((coord d (sites p).val)⁻¹ * mark p * coord d (sites p).val) = _
    simpa only [MulAut.conj_apply,inv_inv] using conjugate_direction (coord d (sites p).val)⁻¹ (mark p)

variable {U : Type} {r : Rooted U} (c : Action s.group U r)

omit [Fintype B] [DecidableEq B] in
private theorem Star.placed_fixed
    (fixed : ∀ j : s.Label sites, ∃ u, c.act (s.element sites j) u = u)
    (p : P) (h : orbitOf S.act (sites p).val = s.orbit) :
    ∃ u, c.act (cast (congrArg (fun q : Orbit S.act => (Fix S.act ((d).point q) : Type)) h)
      (toHome d (sites p).val ⟨mark p,(sites p).property⟩)) u = u :=
  fixed (.inr ⟨p,h⟩)

omit [Fintype B] [DecidableEq B] in
private theorem Star.placed_subgroup
    (fixed : ∀ j : s.Label sites, ∃ u, c.act (s.element sites j) u = u)
    (p : P) (h : orbitOf S.act (sites p).val = s.orbit) :
    ∃ u, ∀ g : Subgroup.zpowers (mark p),
      c.act (cast (congrArg (fun q : Orbit S.act => (Fix S.act ((d).point q) : Type)) h)
        (toHome d (sites p).val (Subgroup.inclusion (Subgroup.zpowers_le.mpr (sites p).property) g))) u = u := by
  obtain ⟨u,f⟩ := s.placed_fixed sites c fixed p h
  let x : Fix S.act (sites p).val := ⟨mark p,(sites p).property⟩
  let z := s.element sites (.inr ⟨p,h⟩)
  refine ⟨u,fun g => ?_⟩
  obtain ⟨n,hn⟩ := g.property
  have eq : Subgroup.inclusion (Subgroup.zpowers_le.mpr (sites p).property) g = x ^ n :=
    Subtype.ext hn.symm
  rw [eq,map_zpow,cast_home_zpow h]
  have powerFixed : Subgroup.zpowers z ≤ Fix c u := Subgroup.zpowers_le.mpr f
  exact powerFixed ⟨n,rfl⟩

omit [Fintype B] in
/-- At a noncyclic vertex the actual incident edge groups and the
assigned original peripherals prevent any free splitting. -/
theorem Star.nonsplit (globalNonabelian : ¬ IsMulCommutative F)
    (global : ¬ HasFreeSplitting (fun p => (mark p).toWord)) :
    let _ := S.decideBasis s.orbit
    ¬ HasFreeSplitting (fun j => ((S.basis s.orbit) (s.element sites j)).toWord) := by
  classical
  dsimp only
  let _ := S.decideBasis s.orbit
  intro split
  obtain ⟨U,r,c,no,moves,free,fixed⟩ :=
    WellNestedWordProblem.RelativeSurfaceMaps.FreeProductTree.graph_pair_model (S.basis s.orbit) (s.element sites) split
  apply moves
  apply no_local_free_split d (MulEquiv.refl F) mark globalNonabelian global s.v c S.atlas.no no free
  · exact fun e h => atlas_ports_elliptic S.atlas s.oldOrbit c (fun p => fixed (.inl p)) e h
  · rintro H ⟨p,rfl⟩
    exact ⟨(sites p).val,Subgroup.zpowers_le.mpr (sites p).property,
      fun h => s.placed_subgroup sites c fixed p h⟩

/-- The marked refinement relation includes every actual cyclic action
relative to all the entries of the local star. -/
theorem Star.refine [Fintype P] (globalNonabelian : ¬ IsMulCommutative F)
    (global : ¬ HasFreeSplitting (fun p => (mark p).toWord)) (live : ∀ p, mark p ≠ 1)
    (action : RelativeCyclicTree (s.element sites)) (leafless : ∀ x, ¬ Pruning.Terminal S.tree x) :
    ∃ T : CyclicDecomposition B 0, CyclicDecomposition.markedStep mark S T ∧
      (∀ x, ¬ Pruning.Terminal T.tree x) ∧
      ∀ p, Elliptic T.act (Subgroup.zpowers (mark p)) := by
  classical
  refine one_vertex_cyclic_step S s.v s.old (s.element sites) (s.live sites live)
    (s.nonsplit sites globalNonabelian global) action mark (s.covered sites live)
    (fun e h => atlas_ports_elliptic S.atlas s.oldOrbit action.action (fun p => action.fixed_mark (.inl p)) e h)
    (fun p => ⟨(sites p).val,(sites p).property,s.placed_fixed sites action.action action.fixed_mark p⟩)
    leafless (atlas_edge_cyclic S.atlas (fun x => (isOfFinOrder_iff_eq_one x).mp))

end WellNestedWordProblem.RelativeSurfaceMaps.InducedTrees

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.InducedTrees.Star.nonsplit
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.InducedTrees.Star.refine

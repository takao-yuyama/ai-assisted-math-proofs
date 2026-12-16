import WellNestedWordProblem.RelativeSurfaceMaps.CylinderOrbitSeparation
import WNGeometryRootedPaths

/-! The sites of a nontrivial peripheral element in a tree of
cylinders. Either a unique cyclic vertex is fixed, or the element
has just one fixed vertex and its centralizer preserves that site. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree.Atlas

open MullerSchupp.GroupTree WellNestedWordProblem.BassSerre WNPlane.FreeFactors
open WellNestedWordProblem.BassSerre.CyclicVertex
open WellNestedWordProblem.Geometry.TreeSplitting
attribute [local instance] WNPlane.projectInstance

variable {G V : Type} [Group G] {t : Rooted V} {a : Action G V t}
variable (A : Atlas a)

theorem edge_switches_side {x y : V} (adj : t.Adj x y) :
    A.side (orbitOf a y) = !(A.side (orbitOf a x)) := by
  obtain ⟨q,g,b,eq⟩ := presented A.domain ⟨x,y,adj⟩
  let e := representative A.domain q
  have side : A.side (orbitOf a e.dst) = !(A.side (orbitOf a e.src)) :=
    A.alt (orbitOf a e.src) (.inl ⟨q,rfl⟩)
  cases b
  · have left : a.act g e.dst = x := congrArg Edge.src eq
    have right : a.act g e.src = y := congrArg Edge.dst eq
    rw [← left,← right,orbit_act,orbit_act,side,Bool.not_not]
  · have left : a.act g e.src = x := congrArg Edge.src eq
    have right : a.act g e.dst = y := congrArg Edge.dst eq
    rw [← left,← right,orbit_act,orbit_act,side]

/-- The centralizer of a nontrivial peripheral element preserves its
fixed cyclic vertex whenever such a vertex exists. -/
theorem fixes_center_of_commute (distinct : A.DistinctCenters)
    {g h : G} {v : V} (live : h ≠ 1) (comm : Commute h g)
    (center : A.side (orbitOf a v) = false) (fixed : a.act h v = v) :
    a.act g v = v := by
  have moves : a.act h (a.act g v) = a.act g v := by
    rw [← act_mul,comm.eq,act_mul,fixed]
  exact distinct (a.act g v) v (by rw [orbit_act,center]) center h live moves fixed

/-- If there is no fixed cyclic vertex, any fixed vertex is unique. -/
theorem only_fixed_without_center {g : G} {x : V} (fixed : a.act g x = x)
    (noCenter : ∀ v, A.side (orbitOf a v) = false → a.act g v ≠ v) :
    ∀ y, a.act g y = y → y = x := by
  intro y hy
  by_contra different
  have sideX : A.side (orbitOf a x) = true := by
    cases side : A.side (orbitOf a x)
    · exact (noCenter x side fixed).elim
    · rfl
  obtain ⟨z,edge,next⟩ := fixed_edge_of_two a g (Ne.symm different) fixed hy
  exact noCenter z (by rw [A.edge_switches_side edge,sideX]; rfl) next

/-- An elliptic element with no fixed cyclic vertex has its unique
fixed vertex preserved by every element of its centralizer. -/
theorem fixes_only_vertex_of_commute {g h : G} {x : V} (comm : Commute h g)
    (fixed : a.act h x = x)
    (noCenter : ∀ v, A.side (orbitOf a v) = false → a.act h v ≠ v) :
    a.act g x = x := by
  apply A.only_fixed_without_center fixed noCenter
  rw [← act_mul,comm.eq,act_mul,fixed]

#print axioms edge_switches_side
#print axioms fixes_center_of_commute
#print axioms only_fixed_without_center
#print axioms fixes_only_vertex_of_commute
end WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree.Atlas

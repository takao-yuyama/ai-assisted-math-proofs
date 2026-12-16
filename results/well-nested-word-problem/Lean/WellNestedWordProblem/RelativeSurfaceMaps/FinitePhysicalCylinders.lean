import WellNestedWordProblem.RelativeSurfaceMaps.FiniteCylinderFibers
import WNBassCylinderCoreDegree

namespace WellNestedWordProblem.BassSerre.Cylinders
open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WellNestedWordProblem.BassSerre.CyclicVertex WNPlane.FreeFactors
open MullerSchupp.ParentCosets (InfiniteOrder)
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open WellNestedMCFG MullerSchupp.GrammarDifferences
attribute [local instance] WNPlane.projectInstance

variable {G V T : Type} [Group G] {t : Rooted V} {a : Action G V t} {ev : T → G}
variable (live : LiveEdges a) (cyclic : CyclicEdges a)
variable (m : Marking ev) (wp : IsWellNestedMCFL {w | read ev w = 1})

@[instance_reducible] noncomputable def upperAction : MulAction G (Upper t) where
  smul := moveEdge a
  one_smul := moveEdge_one a
  mul_smul := moveEdge_mul a

@[instance_reducible] noncomputable def centerAction :
    MulAction G (Center t (direction live)) where
  smul := moveCenter a (direction live)
  one_smul c := Sum.inr.inj ((cylinderAction live cyclic m wp).unit (.inr c))
  mul_smul g h c := Sum.inr.inj ((cylinderAction live cyclic m wp).mul g h (.inr c))

theorem axis_fixes_edge (e : Upper t) : moveEdge a (axis live e) e = e := by
  have orig : Ends t e e.val (t.parent e.val) := Or.inl ⟨rfl,rfl⟩
  have next := move_ends a (axis live e) orig
  obtain ⟨left, right⟩ := axis_ends live e
  rw [left, right] at next
  exact ends_unique t next orig

include cyclic m wp in
/-- The geometric cylinder of an edge has finitely many edges.
The action of the cyclic stabilizer has finite orbits on this
fibre because each edge has an infinite-order stabilizer. -/
theorem cylinder_edges_finite (tf : ∀ x : G, IsOfFinOrder x → x = 1)
    (orbitEdges : FiniteEdgeOrbits a) (c : Center t (direction live)) :
    {e : Upper t | cylinder t (direction live) e = c}.Finite := by
  let _ := upperAction (a := a)
  let _ := centerAction live cyclic m wp
  obtain ⟨es, all⟩ := orbitEdges
  have orbit (e : Upper t) : ∃ q ∈ es, e ∈ MulAction.orbit G q := by
    obtain ⟨q, mem, g, eq⟩ := all e
    exact ⟨q, mem, g, eq⟩
  let K := MulAction.stabilizer G c
  let _ := MulAction.compHom (Upper t) K.subtype
  have equ : K = Fix (cylinderAction live cyclic m wp) (.inr c) := by
    ext g
    change moveCenter a (direction live) g c = c ↔
      Sum.inr (α := V) (moveCenter a (direction live) g c) = Sum.inr c
    exact ⟨congrArg Sum.inr, Sum.inr.inj⟩
  let _ : IsCyclic K := equ.symm ▸ center_cyclic live cyclic m wp tf c
  have finite (e : Upper t) (same : cylinder t (direction live) e = c) :
      (MulAction.orbit K e).Finite := by
    have preserves : moveCenter a (direction live) (axis live e) c = c := by
      rw [←same, moves_cylinder a _ (direction_preserved live (WNPlane.no_plane m wp) cyclic),
        axis_fixes_edge live e]
    let g : K := ⟨axis live e, preserves⟩
    have order : ¬ IsOfFinOrder g := by
      intro h
      obtain ⟨n, hn, eq⟩ := h.exists_pow_eq_one
      exact (WNPlane.MapDirections.infinite_iff _).mp (axis_live live e)
        (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, congrArg Subtype.val eq⟩)
    exact WellNestedWordProblem.RelativeSurfaceMaps.CyclicDirections.finite_cyclic_orbit e g order (axis_fixes_edge live e)
  exact WellNestedWordProblem.RelativeSurfaceMaps.CyclicDirections.finite_fiber (G := G) (cylinder t (direction live))
    (fun g e => (moves_cylinder a _ (direction_preserved live (WNPlane.no_plane m wp) cyclic) g e).symm)
    es orbit c finite

include cyclic m wp in
/-- The old vertices touching a given cylinder form a finite set. -/
theorem cylinder_vertices_finite (tf : ∀ x : G, IsOfFinOrder x → x = 1)
    (orbitEdges : FiniteEdgeOrbits a) (c : Center t (direction live)) :
    {v : V | Touches t (direction live) v c}.Finite := by
  let S := {e : Upper t | cylinder t (direction live) e = c}
  have fin : S.Finite := cylinder_edges_finite live cyclic m wp tf orbitEdges c
  apply ((fin.image (fun e : Upper t => e.val)).union (fin.image (fun e : Upper t => t.parent e.val))).subset
  rintro v ⟨e, eq, rfl | rfl⟩
  · exact Or.inl ⟨e, eq, rfl⟩
  · exact Or.inr ⟨e, eq, rfl⟩

#print axioms cylinder_edges_finite
#print axioms cylinder_vertices_finite
end WellNestedWordProblem.BassSerre.Cylinders

import WellNestedWordProblem.AnnulusSplitting.GeodesicFrontier

/-! The active vertices of a regular trace follow the two directions
of the associated cyclic subgroup in the ordinary word metric. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open MullerSchupp.CenterGeometry (Marking)

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusFrontierPowers {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} (v : Voltage K G) (a : G)
variable {S : Set (V × Geometry.Schreier.Vertex a)}

local notation "D" => liftedGraph v (1 : G)
local notation "U" => regularCutSide v a S
local notation "Vertex" => (V × Geometry.Schreier.Vertex (1 : G))

omit [Fintype V] in
private theorem translate_mem_regular_frontier (j : ℤ) {x : Vertex}
    (hx : x ∈ frontier D U) : translateVertex (a^j) x ∈ frontier D U := by
  obtain ⟨y,edge,separates⟩ := hx
  refine ⟨translateVertex (a^j) y,translateVertex_adj _ edge,?_⟩
  change ¬ (identityGraphToCoset v a (translateVertex (a^j) x) ∈ S ↔
    identityGraphToCoset v a (translateVertex (a^j) y) ∈ S)
  rw [project_translate,project_translate]
  exact separates

omit [Fintype V] in
/-- The frontier of a lifted finite cut is the union of finitely many
orbits of the cyclic deck action. -/
theorem exists_finite_regular_frontier_orbits (cut : FiniteCut (liftedGraph v a) S) :
    ∃ F : Finset Vertex, ↑F ⊆ frontier D U ∧
      ∀ x : Vertex, x ∈ frontier D U ↔ ∃ y ∈ F, ∃ j : ℤ, x = translateVertex (a^j) y := by
  classical
  let P := identityGraphToCoset v a '' frontier D U
  have finite : P.Finite := image_frontier_regularCutSide_finite v a cut
  let f (y : P) : Vertex := y.property.choose
  have mem (y : P) : f y ∈ frontier D U := y.property.choose_spec.1
  have projects (y : P) : identityGraphToCoset v a (f y) = y := y.property.choose_spec.2
  let _ := finite.fintype
  let F := Finset.univ.image f
  have supported : (F : Set Vertex) ⊆ frontier D U := by
    intro w hw
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp (show w ∈ F from hw)
    exact mem y
  refine ⟨F,supported,fun x => ⟨?_,?_⟩⟩
  · intro hx
    let y : P := ⟨identityGraphToCoset v a x,mem_image_of_mem _ hx⟩
    obtain ⟨j,moved⟩ := same_fiber_translate (projects y : identityGraphToCoset v a (f y) = identityGraphToCoset v a x)
    exact ⟨f y,Finset.mem_image.mpr ⟨y,Finset.mem_univ _,rfl⟩,j,moved⟩
  · rintro ⟨y,hy,j,rfl⟩
    exact translate_mem_regular_frontier v a j (supported hy)

omit [Fintype V] [DecidableEq V] in
theorem translated_vertex_out (g : G) (x : Vertex) :
    (translateVertex g x).2.out = g*x.2.out := by
  apply identityCoset_injective
  have outEq (u : Geometry.Schreier.Vertex (1 : G)) : Geometry.Schreier.vertex 1 u.out = u := Quotient.out_eq u
  rw [outEq]
  change translateIdentity g x.2 = Geometry.Schreier.vertex 1 (g * x.2.out)
  exact congrArg (translateIdentity g) (outEq x.2).symm

/-- In the ordinary word metric, the labels of the active vertices of a
lifted positioned cut lie at bounded Hausdorff distance from the powers
of the subgroup generator. -/
theorem active_vertices_regular_trace_near_powers (m : Marking ev)
    (cut : FiniteCut (liftedGraph v a) S) (e : RegularCutEdge v a S)
    (p : RegularCutEdge v a S → EdgePosition) :
    ∃ R : ℕ,
      (∀ z ∈ cutGeodesicTrace v 1 p, ∀ x : Vertex, activeVertex v 1 z x →
        ∃ j : ℤ, (Geometry.wordDistance m).d (a^j) x.2.out ≤ R) ∧
      ∀ j : ℤ, ∃ z ∈ cutGeodesicTrace v 1 p, ∃ x : Vertex,
        activeVertex v 1 z x ∧ (Geometry.wordDistance m).d (a^j) x.2.out ≤ R := by
  classical
  obtain ⟨F,_,orbit⟩ := exists_finite_regular_frontier_orbits v a cut
  let R := (insert e.val.1 F).sup (fun x => (Geometry.wordDistance m).d 1 x.2.out)
  have bound (x : Vertex) (hx : x ∈ insert e.val.1 F) (j : ℤ) :
      (Geometry.wordDistance m).d (a^j) (translateVertex (a^j) x).2.out ≤ R := by
    rw [translated_vertex_out]
    have eq := MullerSchupp.CenterGeometry.dist_translate m.norm (a^j) 1 x.2.out
    change (Geometry.wordDistance m).d (a^j * 1) (a^j * x.2.out) = (Geometry.wordDistance m).d 1 x.2.out at eq
    rw [mul_one] at eq
    exact eq.trans_le (Finset.le_sup (f := fun y : Vertex => (Geometry.wordDistance m).d 1 y.2.out) hx)
  refine ⟨R,?_,?_⟩
  · intro z hz x active
    obtain ⟨y,hy,j,rfl⟩ := (orbit x).mp (activeVertex_mem_frontier_of_mem_cutGeodesicTrace v 1 p hz active)
    exact ⟨j,bound y (Finset.mem_insert_of_mem hy) j⟩
  · intro j
    have start : e.val.1 ∈ frontier D U :=
      ⟨e.val.2,e.property.1,fun iff => e.property.2.2 (iff.mp e.property.2.1)⟩
    let x := translateVertex (a^j) e.val.1
    have onFrontier := translate_mem_regular_frontier v a j start
    obtain ⟨z,hz,active⟩ := (mem_frontier_iff_active_on_cutGeodesicTrace v 1 p x).mp onFrontier
    exact ⟨z,hz,x,active,bound e.val.1 (Finset.mem_insert_self _ _) j⟩

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.active_vertices_regular_trace_near_powers

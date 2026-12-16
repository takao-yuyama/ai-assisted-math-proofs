import WellNestedWordProblem.CubicalGeometry.WallOrbitColorLaw

/-! A finite set of neighboring wall orbits is obtained after the wall
filling. The unfilled proximity graph can have infinite degree. The
finite neighborhoods used by the descending colour types live on the
kernel orbits of walls. -/
namespace WellNestedWordProblem.CubicalGeometry.WallColoring

open WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling (vertex Orbit quotientGraph)
open MeasureTheory

variable {G Q W : Type} [Group G] [Group Q] [MulAction G W]
variable (π : G →* Q) (E : SimpleGraph W)

theorem almost_everywhere_proper_wall_colors_separate {n : ℕ}
    (μ : ProbabilityMeasure (Orbit π.ker W → Fin n))
    (proper : ∀ᵐ c ∂μ.toMeasure, ∀ x y, E.Adj x y → c (vertex π.ker x) ≠ c (vertex π.ker y)) :
    ∀ x y, E.Adj x y → vertex π.ker x ≠ vertex π.ker y := by
  have nonzero : μ.toMeasure ≠ 0 := by
    intro zero
    have impossible : μ.toMeasure Set.univ = 0 := by rw [zero]; simp
    simp at impossible
  let _ : (ae μ.toMeasure).NeBot := ae_neBot.mpr nonzero
  obtain ⟨colour,legal⟩ := proper.exists
  intro x y adjacent same
  exact legal x y adjacent (congrArg colour same)

theorem wall_orbit_neighborhoods (sur : Function.Surjective π)
    (preserves : ∀ (g : G) {x y}, E.Adj x y → E.Adj (g • x) (g • y))
    (separate : ∀ x y, E.Adj x y → vertex π.ker x ≠ vertex π.ker y)
    (F : Finset (W × W))
    (edges : ∀ x y, E.Adj x y → ∃ g : G, (g • x,g • y) ∈ F)
    (finiteImages : ∀ x : W, Finite ((MulAction.stabilizer G x).map π)) :
    letI := OrbitActions.induced (X:=W) π sur
    ∃ N : Orbit π.ker W → Finset (Orbit π.ker W),
      (∀ u v, v∈N u ↔ (quotientGraph π.ker E).Adj u v) ∧
      (∀ (q : Q) u v, q • v ∈ N (q • u) ↔ v ∈ N u) := by
  classical
  let _ := OrbitActions.induced (X:=W) π sur
  let Y := quotientGraph π.ker E
  have moves (q : Q) {u v} (a : Y.Adj u v) : Y.Adj (q • u) (q • v) := by
    obtain ⟨g,rfl⟩ := sur q
    obtain ⟨_,x,y,xy,rfl,rfl⟩ := (SimpleGraph.map_adj' ..).mp a
    rw [OrbitActions.move π sur,OrbitActions.move π sur]
    exact (SimpleGraph.map_adj' ..).mpr ⟨separate _ _ (preserves g xy),_,_,preserves g xy,rfl,rfl⟩
  have stabilizers (u : Orbit π.ker W) : Finite (MulAction.stabilizer Q u) := by
    obtain ⟨x,rfl⟩ := Quotient.mk_surjective u
    rw [show (⟦x⟧ : Orbit π.ker W) = vertex π.ker x from rfl, OrbitActions.stabilizer π sur]
    exact finiteImages x
  let pair (p : W × W) := (vertex π.ker p.1,vertex π.ker p.2)
  have cover (u v) (adj : Y.Adj u v) : ∃ q : Q, (q • u,q • v) ∈ F.image pair := by
    obtain ⟨_,x,y,xy,rfl,rfl⟩ := (SimpleGraph.map_adj' ..).mp adj
    obtain ⟨g,hit⟩ := edges x y xy
    exact ⟨π g,Finset.mem_image.mpr ⟨_,hit,
      Prod.ext (OrbitActions.move π sur g x).symm (OrbitActions.move π sur g y).symm⟩⟩
  let N (u : Orbit π.ker W) := (LinkOrbit.finite_neighbors Y (F.image pair) cover u (stabilizers u)).toFinset
  have member (u v) : v∈N u ↔ Y.Adj u v := Set.Finite.mem_toFinset _
  refine ⟨N,member,?_⟩
  intro q u v
  rw [member,member]
  constructor
  · intro translates
    simpa only [inv_smul_smul] using moves q⁻¹ translates
  · exact moves q

theorem wall_orbit_member_of_nearby
    (N : Orbit π.ker W → Finset (Orbit π.ker W))
    (member : ∀ u v, v∈N u ↔ (quotientGraph π.ker E).Adj u v)
    (separate : ∀ x y, E.Adj x y → vertex π.ker x ≠ vertex π.ker y)
    {x y : W} (adjacent : E.Adj x y) : vertex π.ker y ∈ N (vertex π.ker x) :=
  (member _ _).mpr ((SimpleGraph.map_adj' ..).mpr ⟨separate _ _ adjacent,x,y,adjacent,rfl,rfl⟩)

theorem wall_orbit_color_proper_of_pullback {n : ℕ}
    (N : Orbit π.ker W → Finset (Orbit π.ker W))
    (member : ∀ u v, v∈N u ↔ (quotientGraph π.ker E).Adj u v)
    (c : Orbit π.ker W → Fin n)
    (proper : ∀ x y, E.Adj x y → c (vertex π.ker x) ≠ c (vertex π.ker y)) :
    ∀ u v, v∈N u → c u ≠ c v := by
  intro u v near
  obtain ⟨_,x,y,adjacent,rfl,rfl⟩ := (SimpleGraph.map_adj' ..).mp ((member u v).mp near)
  exact proper x y adjacent

end WellNestedWordProblem.CubicalGeometry.WallColoring

#print axioms WellNestedWordProblem.CubicalGeometry.WallColoring.wall_orbit_neighborhoods

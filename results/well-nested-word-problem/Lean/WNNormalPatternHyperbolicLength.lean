import WNNormalPatternComponents
import WNNormalPatternIdealTriangle
import WNNormalPatternLength
import WNNormalPatternRealization

/-! Use the ideal triangle charts to assign costs to normal arcs and
propagate a boundary coordinate along all the arcs in a component. -/

namespace WellNestedWordProblem.Geometry.NormalPattern

open Filter Set WNExternal.OpenAI.Polyhedron
open scoped BigOperators Topology UpperHalfPlane

noncomputable section

variable {V : Type*} [DecidableEq V] {K : AbstractSimplicialComplex V}

private def finCorners : Fin 3 ≃ IdealTriangle.Corner where
  toFun i := if i = 0 then .zero else if i = 1 then .one else .infinity
  invFun c := match c with
    | .zero => 0
    | .one => 1
    | .infinity => 2
  left_inv i := by fin_cases i <;> decide
  right_inv c := by cases c <;> decide

/-- Choose a copy of the ideal triangle for each triangular face. -/
def triangleCorners (f : Cell K 3) : f.val ≃ IdealTriangle.Corner :=
  (Fintype.equivFinOfCardEq ((Fintype.card_coe f.val).trans f.property.2)).trans finCorners

/-- A collapsed coordinate selects one of the ordered vertices of its edge. -/
def AtEdgeVertex (e : Cell K 2) (t : unitInterval) (u : V) : Prop :=
  ((t : ℝ) = 0 ∧ u = (edgeFirst e).val) ∨ ((t : ℝ) = 1 ∧ u = (edgeLast e).val)

theorem AtEdgeVertex.mem {e : Cell K 2} {t : unitInterval} {u : V}
    (atVertex : AtEdgeVertex e t u) : u ∈ e.val := by
  rcases atVertex with ⟨_,rfl⟩ | ⟨_,rfl⟩
  · exact (edgeFirst e).property
  · exact (edgeLast e).property

theorem exists_edgeVertex_of_endpoint (e : Cell K 2) {t : unitInterval}
    (h : (t : ℝ) = 0 ∨ (t : ℝ) = 1) : ∃ u, AtEdgeVertex e t u := by
  rcases h with zero | one
  · exact ⟨_,Or.inl ⟨zero,rfl⟩⟩
  · exact ⟨_,Or.inr ⟨one,rfl⟩⟩

theorem AtEdgeVertex.coord_one [Fintype V] {e : Cell K 2} {t : unitInterval} {u : V}
    (atVertex : AtEdgeVertex e t u) : (edgeParameter e t).val u = 1 := by
  rcases atVertex with ⟨coord,rfl⟩ | ⟨coord,rfl⟩
  · have zero : t = 0 := Subtype.ext coord
    rw [zero, edgeParameter_zero]
    exact vertex_coordinate_self (K := K) _
  · have one : t = 1 := Subtype.ext coord
    rw [one, edgeParameter_one]
    exact vertex_coordinate_self (K := K) _

def idealSide (f : Cell K 3) (e : Cell K 2) (inc : cellIncidence e f) : IdealTriangle.DirectedSide :=
  let x : f.val := ⟨(edgeFirst e).val, inc (edgeFirst e).property⟩
  let y : f.val := ⟨(edgeLast e).val, inc (edgeLast e).property⟩
  IdealTriangle.DirectedSide.between (triangleCorners f x) (triangleCorners f y)
    (fun eq => edgeFirst_ne_edgeLast e (congrArg (fun z : f.val => z.val) ((triangleCorners f).injective eq)))

theorem idealSide_atCorner_iff {e : Cell K 2} {f : Cell K 3} (inc : cellIncidence e f)
    (t : unitInterval) (u : f.val) :
    (idealSide f e inc).AtCorner t (triangleCorners f u) ↔ AtEdgeVertex e t u.val := by
  have cornerEqual (j : f.val) : triangleCorners f u = triangleCorners f j ↔ u.val = j.val :=
    ⟨fun h => congrArg Subtype.val ((triangleCorners f).injective h),
      fun h => congrArg (triangleCorners f) (Subtype.ext h)⟩
  simp only [IdealTriangle.DirectedSide.AtCorner, idealSide, IdealTriangle.DirectedSide.between_first,
    IdealTriangle.DirectedSide.between_last, cornerEqual, AtEdgeVertex]

/-- The distance in a triangle's ideal chart between two points of its
incident sides. The costs used by arc germs always have both incidences. -/
def hyperbolicCost (K : AbstractSimplicialComplex V) : LocalLength (Cell K 2) (Cell K 3) := by
  classical
  exact fun f e d p =>
    if he : cellIncidence e f then
      if hd : cellIncidence d f then dist ((idealSide f e he).point p.1) ((idealSide f d hd).point p.2)
      else 0
    else 0

theorem hyperbolicCost_of_incident {f : Cell K 3} {e d : Cell K 2}
    (he : cellIncidence e f) (hd : cellIncidence d f) (p : EdgePosition × EdgePosition) :
    hyperbolicCost K f e d p = dist ((idealSide f e he).point p.1) ((idealSide f d hd).point p.2) := by
  simp [hyperbolicCost, he, hd]

/-- Every incident triangle gives the same distance along a shared edge. -/
theorem hyperbolicCost_same_edge {f : Cell K 3} {e : Cell K 2}
    (inc : cellIncidence e f) (p : EdgePosition × EdgePosition) :
    hyperbolicCost K f e e p =
      dist (IdealTriangle.sideCoordinate p.1) (IdealTriangle.sideCoordinate p.2) := by
  rw [hyperbolicCost_of_incident inc inc, IdealTriangle.DirectedSide.dist_point_eq]

theorem hyperbolicCost_nonneg (f : Cell K 3) (e d : Cell K 2) (p : EdgePosition × EdgePosition) :
    0 ≤ hyperbolicCost K f e d p := by
  by_cases he : cellIncidence e f <;> by_cases hd : cellIncidence d f <;>
    simp [hyperbolicCost, he, hd]

theorem continuous_hyperbolicCost (f : Cell K 3) (e d : Cell K 2) :
    Continuous (hyperbolicCost K f e d) := by
  change Continuous (fun p => hyperbolicCost K f e d p)
  by_cases he : cellIncidence e f
  · by_cases hd : cellIncidence d f
    · simp only [hyperbolicCost_of_incident he hd]
      exact ((idealSide f e he).continuous_point.comp continuous_fst).dist
        ((idealSide f d hd).continuous_point.comp continuous_snd)
    · simp only [hyperbolicCost, dite_eq_left he, dite_eq_right hd]
      exact continuous_const
  · simp only [hyperbolicCost, dite_eq_right he]
    exact continuous_const

theorem hyperbolicCost_symm (f : Cell K 3) (e d : Cell K 2) (x y : EdgePosition) :
    hyperbolicCost K f e d (x,y) = hyperbolicCost K f d e (y,x) := by
  by_cases he : cellIncidence e f <;> by_cases hd : cellIncidence d f <;>
    simp [hyperbolicCost, he, hd, dist_comm]

theorem atEdgeVertex_of_cost_bounded {ι : Type*} {l : Filter ι} [NeBot l]
    {f : Cell K 3} {e d : Cell K 2} (he : cellIncidence e f) (hd : cellIncidence d f)
    {p q : ι → EdgePosition} {t w : unitInterval} {u : V} {M : ℝ}
    (hp : Tendsto (fun i => (p i : ℝ)) l (𝓝 (t : ℝ)))
    (hq : Tendsto (fun i => (q i : ℝ)) l (𝓝 (w : ℝ)))
    (start : AtEdgeVertex e t u) (bound : ∀ᶠ i in l, hyperbolicCost K f e d (p i,q i) ≤ M) :
    AtEdgeVertex d w u := by
  let a : f.val := ⟨u,he start.mem⟩
  have first := (idealSide_atCorner_iff he t a).mpr start
  have radius : ∀ᶠ i in l, dist ((idealSide f e he).point (p i)) ((idealSide f d hd).point (q i)) ≤ M := by
    simpa only [hyperbolicCost_of_incident he hd] using bound
  exact (idealSide_atCorner_iff hd w a).mp
    (IdealTriangle.DirectedSide.atCorner_of_dist_le hp hq first radius)

namespace NormalType

variable {P : Type*} (s : NormalType (cellIncidence (K := K)) P)

theorem hyperbolic_germLength_le_twice_total [Finite (Germ cellIncidence s.edge)]
    (p : P → EdgePosition) (g : Germ cellIncidence s.edge) :
    s.germLength (hyperbolicCost K) p g ≤ 2 * s.totalLength (hyperbolicCost K) p := by
  let _ := Fintype.ofFinite (Germ cellIncidence s.edge)
  have nonneg (h : Germ cellIncidence s.edge) : 0 ≤ s.germLength (hyperbolicCost K) p h :=
    hyperbolicCost_nonneg _ _ _ _
  have bound : s.germLength (hyperbolicCost K) p g ≤ ∑ h, s.germLength (hyperbolicCost K) p h :=
    Finset.single_le_sum (fun h _ => nonneg h) (Finset.mem_univ g)
  unfold totalLength
  linarith only [bound]

/-- A bounded-length component has a single ambient vertex in its
compactified limit as soon as one of its edge coordinates reaches that vertex. -/
theorem atEdgeVertex_of_reachable {ι : Type*} {l : Filter ι} [NeBot l]
    (p : ι → P → EdgePosition) (t : P → unitInterval)
    (near : ∀ u, Tendsto (fun i => (p i u : ℝ)) l (𝓝 (t u : ℝ)))
    (bounded : ∀ g : Germ cellIncidence s.edge, ∃ M : ℝ,
      ∀ᶠ i in l, s.germLength (hyperbolicCost K) (p i) g ≤ M)
    {root : P} {u : V} (start : AtEdgeVertex (s.edge root) (t root) u)
    {q : P} (reaches : s.arcGraph.Reachable root q) : AtEdgeVertex (s.edge q) (t q) u := by
  refine s.propagate_on_component (T := fun q => AtEdgeVertex (s.edge q) (t q) u)
    reaches start fun g first => ?_
  have second : cellIncidence (s.edge (s.other g).vertex) g.face := by
    rw [← s.other_face g]
    exact (s.other g).property
  obtain ⟨M, bound⟩ := bounded g
  exact atEdgeVertex_of_cost_bounded g.property second (near _) (near _) first bound

end NormalType

end

end WellNestedWordProblem.Geometry.NormalPattern

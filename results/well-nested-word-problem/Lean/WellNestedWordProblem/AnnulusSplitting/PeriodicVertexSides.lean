import WellNestedWordProblem.AnnulusSplitting.ShiftedCrossing

/-! Late vertices near cyclic directions detect the signed side of a
regular cut. These vertex sides can be nested when the traces are disjoint. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary WellNestedWordProblem.Geometry.Quasiconvex

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusPeriodicVertexSides {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {m : Marking ev}

local notation "D" => liftedGraph v (1 : G)
local notation "O" => Geometry.wordDistance m
local notation "Vertex" => (V × Geometry.Schreier.Vertex (1 : G))
local notation "BoundaryAtOne" => Boundary (Geometry.wordDistance m) (1 : G)

namespace LocallyShortestAxis

variable {a b : G}

abbrev vertexSide (A : LocallyShortestAxis v a) (i : Bool) : Set Vertex :=
  cutVertexSide 1 (regularCutSide v a A.shore) i

theorem vertexSide_not (A : LocallyShortestAxis v a) (i : Bool) :
    A.vertexSide (!i) = (A.vertexSide i)ᶜ := by
  cases i
  · change regularCutSide v a A.shore = (regularCutSide v a A.shore)ᶜᶜ
    exact (compl_compl _).symm
  · rfl

theorem vertexSide_eq_of_deck_shore (A : LocallyShortestAxis v a) (B : LocallyShortestAxis v b) (g : G)
    (shore : regularCutSide v b B.shore = translateVertex g⁻¹ ⁻¹' regularCutSide v a A.shore)
    (s : Bool) : B.vertexSide s = translateVertex g⁻¹ ⁻¹' A.vertexSide s := by
  change cutVertexSide 1 (regularCutSide v b B.shore) s =
    translateVertex g⁻¹ ⁻¹' cutVertexSide 1 (regularCutSide v a A.shore) s
  rw [shore]
  cases s <;> rfl

/-- Bounded neighbourhoods of large positive powers follow the same
vertex side as their boundary direction. -/
theorem eventually_vertexSide_of_shadowed_powers (A : LocallyShortestAxis v a) (P : AxisPoles m a)
    (ambient : (D).Preconnected) (dim : ∀ F ∈ K.faces, F.card ≤ 3) (δ : ℕ)
    (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ) {g : G}
    (live : Function.Injective (fun n : ℤ => g ^ n)) {x : BoundaryAtOne}
    (path : Shadows m (repr x) (fun n : ℕ => g ^ n)) (off : x ∉ P.points)
    (i : Bool) (atSide : x ∈ A.idealSide m i) (R : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ y : Vertex, (O).d (g ^ n) y.2.out ≤ R → y ∈ A.vertexSide i := by
  obtain ⟨Q, convex⟩ := P.exists_quasiconvex δ hyp
  have near := (mem_regionIdealBoundary_regular_side_iff v m a A.positions ambient dim δ Q hyp convex
    A.finiteCut A.edge i x).mp atSide
  have offTrace : ¬ NearRegularTrace v a A.positions m x := by
    rw [nearRegularTrace_iff_mem_cyclicLimitSet v a A.positions m A.finiteCut A.edge x, P.limit_eq δ hyp]
    exact off
  obtain ⟨L, close⟩ := path
  obtain ⟨N, sides⟩ := eventually_vertices_on_side_near_ray v m a A.positions ambient dim δ Q (L + R) hyp
    convex A.finiteCut A.edge i x offTrace near
  obtain ⟨M, far⟩ := powers_diverge m (metricGroup_injective_zpowers live) (N + L)
  refine ⟨M, fun n hn y hy => ?_⟩
  obtain ⟨j, hj⟩ := close n
  change (O).d ((repr x).pt j) (g ^ n) ≤ L at hj
  have lower := far n hn
  change N + L ≤ (O).d 1 (letI := Geometry.Electric.Combing.toGroup G; g ^ n) at lower
  rw [congrFun (metricGroup_npowers g) n] at lower
  have radius := (O).triangle 1 ((repr x).pt j) (g ^ n)
  rw [(repr x).rad] at radius
  have late : N ≤ j := by omega
  exact sides j late y (((O).triangle _ _ _).trans (Nat.add_le_add hj hy))

/-- Disjoint traces with a shared ideal point on each pair of
corresponding sides have comparable selected vertex shores. -/
theorem vertexSides_comparable_of_disjoint_traces (A : LocallyShortestAxis v a) (B : LocallyShortestAxis v b)
    (P : AxisPoles m a) (Q : AxisPoles m b) (ambient : (D).Preconnected) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ) (apart : Disjoint A.trace B.trace)
    (i j : Bool) {p q : BoundaryAtOne}
    (pos : p ∈ A.idealSide m i ∩ B.idealSide m j) (neg : q ∈ A.idealSide m (!i) ∩ B.idealSide m (!j))
    (posOff : p ∉ Q.points) (negOff : q ∉ Q.points) :
    A.vertexSide i ⊆ B.vertexSide j ∨ B.vertexSide j ⊆ A.vertexSide i := by
  have joined := (isPathConnected_cutGeodesicTrace v 1 B.positions ⟨B.edge⟩ B.connected).isConnected.2
  obtain ⟨k, contained⟩ := exists_cutGeodesicSide_of_preconnected v 1 A.positions dim joined
    (fun _ atB atA => Set.disjoint_left.mp apart atA atB)
  obtain ⟨J, convexA⟩ := P.exists_quasiconvex δ hyp
  obtain ⟨L, convexB⟩ := Q.exists_quasiconvex δ hyp
  have included (s t : Bool) (different : s ≠ k) {x : BoundaryAtOne}
      (atA : x ∈ A.idealSide m s) (atB : x ∈ B.idealSide m t) (off : x ∉ Q.points) :
      A.vertexSide s ⊆ B.vertexSide t := by
    have avoids : A.side s ⊆ B.traceᶜ := by
      intro z hz hit
      have also := contained hit
      have disjoint := Set.disjoint_left.mp (disjoint_cutGeodesicSides v 1 A.positions)
      cases s <;> cases k
      · exact different rfl
      · exact disjoint also hz
      · exact disjoint hz also
      · exact different rfl
    have offLimit : x ∉ limitSet m (letI := Geometry.Electric.Combing.toGroup G; Subgroup.zpowers b) := by
      rw [Q.limit_eq δ hyp]
      exact off
    have geom := subset_side_of_preconnected_near_ideal_point v m b B.positions ambient dim δ L hyp convexB
      B.finiteCut B.edge t offLimit atB (A.pathConnected_side ambient s).isConnected.2 avoids
      ((mem_regionIdealBoundary_regular_side_iff v m a A.positions ambient dim δ J hyp convexA
        A.finiteCut A.edge s x).mp atA)
    intro z hz
    exact (vertex_mem_cutGeodesicSide_iff v 1 B.positions t z).mp
      (geom ((vertex_mem_cutGeodesicSide_iff v 1 A.positions s z).mpr hz))
  by_cases same : i = k
  · have other : (!i) ≠ k := fun eq => (Bool.eq_not_self i).mp (same.trans eq.symm)
    have negInclude := included (!i) (!j) other neg.1 neg.2 negOff
    rw [A.vertexSide_not, B.vertexSide_not] at negInclude
    exact Or.inr (compl_subset_compl.mp negInclude)
  · exact Or.inl (included i j same pos.1 pos.2 posOff)

end LocallyShortestAxis

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestAxis.eventually_vertexSide_of_shadowed_powers
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestAxis.vertexSides_comparable_of_disjoint_traces

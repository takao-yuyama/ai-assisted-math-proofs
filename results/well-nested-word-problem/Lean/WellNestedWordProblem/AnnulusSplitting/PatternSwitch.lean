import WellNestedWordProblem.AnnulusSplitting.PatternPathCrossings
import WNNormalPatternHyperbolicCorners

/-! Exchange the mates of two distinct normal arcs in the same triangle.
The edge pattern stays fixed. If the new pairs preserve coorientation,
the edge-essential condition and the affine intersection index are preserved. -/

namespace WellNestedWordProblem.Geometry.NormalPattern.NormalType

open scoped BigOperators

variable {E F P : Type*} {inc : E → F → Prop}

/-- Two different arcs in one face whose exchanged pairs still join
different edges. -/
structure ArcSwitch (s : NormalType inc P) where
  first : Germ inc s.edge
  second : Germ inc s.edge
  different : first ≠ second
  separate : s.other first ≠ second
  same_face : first.face = second.face
  first_edges : s.edge (s.other second).vertex ≠ s.edge first.vertex
  second_edges : s.edge (s.other first).vertex ≠ s.edge second.vertex

namespace ArcSwitch

variable {s : NormalType inc P} (S : ArcSwitch s)

noncomputable section

private def swap : Germ inc s.edge ≃ Germ inc s.edge :=
  open Classical in Equiv.swap S.first S.second

private def mate (x : Germ inc s.edge) : Germ inc s.edge := S.swap (s.other (S.swap x))

private theorem swap_face (x : Germ inc s.edge) : (S.swap x).face = x.face := by
  classical
  by_cases first : x = S.first
  · rw [first,swap,Equiv.swap_apply_left,S.same_face]
  by_cases second : x = S.second
  · rw [second,swap,Equiv.swap_apply_right,S.same_face]
  rw [swap,Equiv.swap_apply_of_ne_of_ne first second]

private theorem other_second_ne_first : s.other S.second ≠ S.first := by
  intro eq
  exact S.separate ((congrArg s.other eq.symm).trans (s.other_other S.second))

private theorem swap_fixes_firstMate : S.swap (s.other S.first) = s.other S.first :=
  open Classical in Equiv.swap_apply_of_ne_of_ne (s.other_ne _) S.separate

private theorem swap_fixes_secondMate : S.swap (s.other S.second) = s.other S.second :=
  open Classical in Equiv.swap_apply_of_ne_of_ne S.other_second_ne_first (s.other_ne _)

private theorem mate_first : S.mate S.first = s.other S.second := by
  classical
  have eq : S.swap S.first = S.second := Equiv.swap_apply_left _ _
  rw [mate,eq,S.swap_fixes_secondMate]

private theorem mate_second : S.mate S.second = s.other S.first := by
  classical
  have eq : S.swap S.second = S.first := Equiv.swap_apply_right _ _
  rw [mate,eq,S.swap_fixes_firstMate]

private theorem mate_cases (x : Germ inc s.edge) :
    (x = S.first ∧ S.mate x = s.other S.second) ∨
    (x = S.second ∧ S.mate x = s.other S.first) ∨
    (x = s.other S.first ∧ S.mate x = S.second) ∨
    (x = s.other S.second ∧ S.mate x = S.first) ∨
    S.mate x = s.other x := by
  classical
  have swapFirst : S.swap S.first = S.second := Equiv.swap_apply_left _ _
  have swapSecond : S.swap S.second = S.first := Equiv.swap_apply_right _ _
  by_cases first : x = S.first
  · exact Or.inl ⟨first,first.symm ▸ S.mate_first⟩
  by_cases second : x = S.second
  · exact Or.inr (Or.inl ⟨second,second.symm ▸ S.mate_second⟩)
  by_cases firstMate : x = s.other S.first
  · exact Or.inr (Or.inr (Or.inl ⟨firstMate,by
      rw [firstMate,mate,S.swap_fixes_firstMate,s.other_other,swapFirst]⟩))
  by_cases secondMate : x = s.other S.second
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨secondMate,by
      rw [secondMate,mate,S.swap_fixes_secondMate,s.other_other,swapSecond]⟩)))
  have otherFirst : s.other x ≠ S.first := fun eq => firstMate (s.other_other x ▸ congrArg s.other eq)
  have otherSecond : s.other x ≠ S.second := fun eq => secondMate (s.other_other x ▸ congrArg s.other eq)
  exact Or.inr (Or.inr (Or.inr (Or.inr (by
    simp only [mate,swap,Equiv.swap_apply_of_ne_of_ne first second,
      Equiv.swap_apply_of_ne_of_ne otherFirst otherSecond]))))

/-- Switch the two pairs of germs and leave all other pairs unchanged. -/
def pattern : NormalType inc P where
  edge := s.edge
  other := S.mate
  other_other x := by
    classical
    simp only [mate,swap,Equiv.swap_apply_self]
    rw [s.other_other (Equiv.swap S.first S.second x),Equiv.swap_apply_self]
  other_face x := (S.swap_face _).trans ((s.other_face _).trans (S.swap_face x))
  other_edge x := by
    rcases S.mate_cases x with ⟨rfl,eq⟩ | ⟨rfl,eq⟩ | ⟨rfl,eq⟩ | ⟨rfl,eq⟩ | eq
    · exact eq ▸ S.first_edges
    · exact eq ▸ S.second_edges
    · exact eq ▸ S.second_edges.symm
    · exact eq ▸ S.first_edges.symm
    · exact eq ▸ s.other_edge x

instance instFiniteGermEdgePattern [Finite (Germ inc s.edge)] : Finite (Germ inc S.pattern.edge) :=
  inferInstanceAs (Finite (Germ inc s.edge))

@[simp] theorem pattern_other_first : S.pattern.other S.first = s.other S.second := S.mate_first

@[simp] theorem pattern_other_second : S.pattern.other S.second = s.other S.first := S.mate_second

/-- For symmetric local arc lengths, the total length changes by exactly
the change in the sum of the two re-paired arcs. -/
theorem totalLength_sub [Finite (Germ inc s.edge)] (cost : LocalLength E F) (p : P → EdgePosition)
    (symmetric : ∀ f e d x y, cost f e d (x,y) = cost f d e (y,x)) :
    S.pattern.totalLength cost p - s.totalLength cost p =
      (S.pattern.germLength cost p S.first + S.pattern.germLength cost p S.second) -
        (s.germLength cost p S.first + s.germLength cost p S.second) := by
  classical
  let _ := Fintype.ofFinite (Germ inc s.edge)
  let changed : Finset (Germ inc s.edge) := {S.first,S.second,s.other S.first,s.other S.second}
  let delta (x : Germ inc s.edge) := S.pattern.germLength cost p x - s.germLength cost p x
  have vanishes (x : Germ inc s.edge) (outside : x ∉ changed) : delta x = 0 := by
    have unchanged : S.mate x = s.other x := by
      rcases S.mate_cases x with ⟨eq,_⟩ | ⟨eq,_⟩ | ⟨eq,_⟩ | ⟨eq,_⟩ | eq
      all_goals first | exact eq | exact (outside (by simp [changed,eq])).elim
    have same : S.pattern.other x = s.other x := unchanged
    simp only [delta,germLength,same,sub_eq_zero]
    rfl
  have newFirst := S.pattern.germLength_other cost p symmetric S.first
  have newSecond := S.pattern.germLength_other cost p symmetric S.second
  rw [S.pattern_other_first] at newFirst
  rw [S.pattern_other_second] at newSecond
  have deltaFirst : delta (s.other S.first) =
      S.pattern.germLength cost p S.second - s.germLength cost p S.first := by
    simp only [delta,newSecond,s.germLength_other cost p symmetric S.first]
  have deltaSecond : delta (s.other S.second) =
      S.pattern.germLength cost p S.first - s.germLength cost p S.second := by
    simp only [delta,newFirst,s.germLength_other cost p symmetric S.second]
  have matesDifferent : s.other S.first ≠ s.other S.second :=
    fun h => S.different (s.other_other.injective h)
  have localSum :
      (∑ x ∈ changed, delta x) =
        2 * ((S.pattern.germLength cost p S.first + S.pattern.germLength cost p S.second) -
          (s.germLength cost p S.first + s.germLength cost p S.second)) := by
    have firstNotMem : S.first ∉ ({S.second,s.other S.first,s.other S.second} : Finset _) := by
      simp [S.different,Ne.symm (s.other_ne S.first),Ne.symm S.other_second_ne_first]
    have secondNotMem : S.second ∉ ({s.other S.first,s.other S.second} : Finset _) := by
      simp [Ne.symm S.separate,Ne.symm (s.other_ne S.second)]
    have mateNotMem : s.other S.first ∉ ({s.other S.second} : Finset _) :=
      fun h => matesDifferent (Finset.mem_singleton.mp h)
    rw [show changed = insert S.first {S.second,s.other S.first,s.other S.second} from rfl,
      Finset.sum_insert firstNotMem,Finset.sum_insert secondNotMem,Finset.sum_insert mateNotMem,
      Finset.sum_singleton,deltaFirst,deltaSecond]
    dsimp [delta]
    ring
  unfold NormalType.totalLength
  change (∑ x : Germ inc s.edge, S.pattern.germLength cost p x) / 2 -
    (∑ x : Germ inc s.edge, s.germLength cost p x) / 2 = _
  rw [← sub_div]
  calc
    _ = (∑ x : Germ inc s.edge, delta x) / 2 := by
      apply congrArg (fun y : ℝ => y / 2)
      symm
      exact Finset.sum_sub_distrib (s := (Finset.univ : Finset (Germ inc s.edge)))
        (f := fun x => S.pattern.germLength cost p x) (g := fun x => s.germLength cost p x)
    _ = _ := by
      rw [← Finset.sum_subset (Finset.subset_univ changed) (fun x _ hx => vanishes x hx),localSum]
      ring

end

end ArcSwitch

open WNExternal.OpenAI.Polyhedron

section Lifted

variable {V G A P : Type} [DecidableEq V] [Group G] [MulAction Gᵐᵒᵖ A]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G}
variable {s : NormalType (LiftIncidence v A) P} {sign : P → V → ℤ} (S : ArcSwitch s)

/-- If the new pairs agree in sign at their common corners, the switch
preserves the original coorientation. -/
theorem ArcSwitch.coorientation (orient : s.Coorientation sign)
    (first : ∀ {i : V}, i ∈ (s.edge S.first.vertex).base.val →
      i ∈ (s.edge (s.other S.second).vertex).base.val → sign S.first.vertex i = sign (s.other S.second).vertex i)
    (second : ∀ {i : V}, i ∈ (s.edge S.second.vertex).base.val →
      i ∈ (s.edge (s.other S.first).vertex).base.val → sign S.second.vertex i = sign (s.other S.first).vertex i) :
    S.pattern.Coorientation sign := by
  refine ⟨orient.unit,orient.reverse,fun x i hi hj => ?_⟩
  change i ∈ (s.edge (S.mate x).vertex).base.val at hj
  change sign x.vertex i = sign (S.mate x).vertex i
  rcases S.mate_cases x with ⟨rfl,eq⟩ | ⟨rfl,eq⟩ | ⟨rfl,eq⟩ | ⟨rfl,eq⟩ | eq
  · rw [eq] at hj ⊢
    exact first hi hj
  · rw [eq] at hj ⊢
    exact second hi hj
  · rw [eq] at hj ⊢
    exact (second hj hi).symm
  · rw [eq] at hj ⊢
    exact (first hj hi).symm
  · rw [eq] at hj ⊢
    exact orient.across x hi hj

/-- Changing the pairing of the germs does not change the signed edge
crossing, since the edge and sign of every pattern point stay fixed. -/
theorem ArcSwitch.signedEdgeCrossing_eq :
    S.pattern.signedEdgeCrossing sign = s.signedEdgeCrossing sign := rfl

end Lifted

end WellNestedWordProblem.Geometry.NormalPattern.NormalType

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WNExternal.OpenAI.Polyhedron WellNestedWordProblem.Geometry.NormalPattern NormalType
open scoped Topology UpperHalfPlane
attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusPatternSwitch {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G P : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {a : G}
variable {s : NormalType (LiftIncidence v (Geometry.Schreier.Vertex a)) P} {sign : P → V → ℤ}

omit [Fintype V] in
theorem essentialForEdgePaths_of_switch (S : ArcSwitch s)
    (orient : S.pattern.Coorientation sign) (essential : EdgeEssential (liftedGraph v a) (s.signedEdgeCrossing sign)) :
    EssentialForEdgePaths v a S.pattern :=
  ⟨sign,orient,S.signedEdgeCrossing_eq.symm ▸ essential⟩

/-- The same primitive serves before and after switching two arcs. -/
def PatternPotential.switch (H : PatternPotential s sign) (S : ArcSwitch s) :
    PatternPotential S.pattern sign :=
  ⟨H.vertexValue,fun adjacent => S.signedEdgeCrossing_eq.symm ▸ H.alongEdge adjacent⟩

@[simp] theorem PatternPotential.switch_affineHeight (H : PatternPotential s sign) (S : ArcSwitch s) :
    (H.switch S).affineHeight = H.affineHeight := rfl

/-- A cooriented switch preserves the signed geometric count whenever
the two counts are taken using transverse subdivisions on the proper curve.
Positions along the fixed edges may also change. -/
theorem PatternPotential.common_intersection_count_switch [Finite P] (H : PatternPotential s sign)
    (S : ArcSwitch s) (orient : s.Coorientation sign) (switched : S.pattern.Coorientation sign)
    (p q : P → Ioo (0 : ℝ) 1) (γ : C(ℝ, CosetCover v a)) (proper : IsProperMap γ) :
    ∃ index : ℤ, TransverseSubdivision.StableIntersectionCount s p sign γ index ∧
      TransverseSubdivision.StableIntersectionCount S.pattern q sign γ index := by
  obtain ⟨index,stable,_⟩ := H.existsUnique_affineIndex γ proper
  exact ⟨index,TransverseSubdivision.exists_tail_window_for_intersection_count H orient proper stable,
    TransverseSubdivision.exists_tail_window_for_intersection_count (H.switch S) switched proper stable⟩

/-- In a least-length edge-essential normal pattern of a fixed weight,
the two arcs in a cooriented switch cannot have a strictly shorter new pairing. -/
theorem arcSum_le_of_hyperbolic_minimality {n : ℕ}
    {s : NormalType (LiftIncidence v (Geometry.Schreier.Vertex a)) (Fin n)} {sign : Fin n → V → ℤ}
    (S : ArcSwitch s) (p : Positions n) (orient : S.pattern.Coorientation sign)
    (essential : EdgeEssential (liftedGraph v a) (s.signedEdgeCrossing sign))
    (shortest : ∀ (r : NormalType (LiftIncidence v (Geometry.Schreier.Vertex a)) (Fin n)) (q : Positions n),
      EssentialForEdgePaths v a r →
      hyperbolicLength K n ((LiftedCell.incidenceCover v (Geometry.Schreier.Vertex a)).project s) p ≤
        hyperbolicLength K n ((LiftedCell.incidenceCover v (Geometry.Schreier.Vertex a)).project r) q) :
    let cost : LocalLength (CoverCell v a 2) (CoverCell v a 3) :=
      fun f e d => hyperbolicCost K f.base e.base d.base
    s.germLength cost p S.first + s.germLength cost p S.second ≤
      S.pattern.germLength cost p S.first + S.pattern.germLength cost p S.second := by
  let cover := LiftedCell.incidenceCover v (Geometry.Schreier.Vertex a)
  let _ : Finite (Germ (LiftIncidence v (Geometry.Schreier.Vertex a)) s.edge) := cover.finite_germs s
  let cost : LocalLength (CoverCell v a 2) (CoverCell v a 3) :=
    fun f e d => hyperbolicCost K f.base e.base d.base
  have bound := shortest S.pattern p (essentialForEdgePaths_of_switch S orient essential)
  simp only [hyperbolicLength,IncidenceCover.project_totalLength] at bound
  change s.totalLength cost p ≤ S.pattern.totalLength cost p at bound
  have changeLength := S.totalLength_sub cost p (fun f e d x y => hyperbolicCost_symm f.base e.base d.base x y)
  change s.germLength cost p S.first + s.germLength cost p S.second ≤ _
  linarith only [bound,changeLength]

/-- The endpoint of a germ, expressed in the ideal triangle of its face. -/
noncomputable def idealPoint (s : NormalType (LiftIncidence v (Geometry.Schreier.Vertex a)) P)
    (p : P → EdgePosition) (g : Germ (LiftIncidence v (Geometry.Schreier.Vertex a)) s.edge) : ℍ :=
  (idealSide g.face.base (s.edge g.vertex).base (LiftedCell.Incidence.base_subset g.property)).point
    (p g.vertex)

omit [Fintype V] in
private theorem side_point_eq {e : Cell K 2} {f g : Cell K 3} (same : f = g)
    (left : cellIncidence e f) (right : cellIncidence e g) (t : EdgePosition) :
    (idealSide f e left).point t = (idealSide g e right).point t := by
  subst g
  rfl

omit [Fintype V] in
/-- The local length of an oriented arc is the hyperbolic distance
between its endpoints in the ideal chart of its face. -/
theorem germLength_eq_ideal_dist (s : NormalType (LiftIncidence v (Geometry.Schreier.Vertex a)) P)
    (p : P → EdgePosition) (g : Germ (LiftIncidence v (Geometry.Schreier.Vertex a)) s.edge) :
    s.germLength (fun (f : CoverCell v a 3) (e d : CoverCell v a 2) =>
      hyperbolicCost K f.base e.base d.base) p g =
      dist (idealPoint s p g) (idealPoint s p (s.other g)) := by
  unfold NormalType.germLength idealPoint
  dsimp only
  rw [hyperbolicCost_of_incident (LiftedCell.Incidence.base_subset g.property)
    (LiftedCell.Incidence.base_subset (s.other_incidence g))]
  apply congrArg (dist _)
  apply side_point_eq
  exact congrArg LiftedCell.base (s.other_face g).symm

/-- In a minimal pattern, two arcs with a cooriented normal exchange
cannot pass through a common point that makes one of the re-paired
paths turn. -/
theorem no_noncollinear_switch_of_hyperbolic_minimality {n : ℕ}
    {s : NormalType (LiftIncidence v (Geometry.Schreier.Vertex a)) (Fin n)} {sign : Fin n → V → ℤ}
    (S : ArcSwitch s) (p : Positions n) (orient : S.pattern.Coorientation sign)
    (essential : EdgeEssential (liftedGraph v a) (s.signedEdgeCrossing sign))
    (shortest : ∀ (r : NormalType (LiftIncidence v (Geometry.Schreier.Vertex a)) (Fin n)) (q : Positions n),
      EssentialForEdgePaths v a r →
      hyperbolicLength K n ((LiftedCell.incidenceCover v (Geometry.Schreier.Vertex a)).project s) p ≤
        hyperbolicLength K n ((LiftedCell.incidenceCover v (Geometry.Schreier.Vertex a)).project r) q)
    (z : ℍ)
    (first : dist (idealPoint s p S.first) (idealPoint s p (s.other S.first)) =
      dist (idealPoint s p S.first) z + dist z (idealPoint s p (s.other S.first)))
    (second : dist (idealPoint s p S.second) (idealPoint s p (s.other S.second)) =
      dist (idealPoint s p S.second) z + dist z (idealPoint s p (s.other S.second))) :
    ¬ IdealTriangle.NoncollinearAt (idealPoint s p S.first) z (idealPoint s p (s.other S.second)) := by
  intro turn
  have shorter := IdealTriangle.dist_sum_lt_of_repairing _ _ _ _ z first second turn
  have minimal := arcSum_le_of_hyperbolic_minimality S p orient essential shortest
  dsimp only at minimal
  rw [germLength_eq_ideal_dist s p S.first,germLength_eq_ideal_dist s p S.second,
    germLength_eq_ideal_dist S.pattern p S.first,germLength_eq_ideal_dist S.pattern p S.second,
    S.pattern_other_first,S.pattern_other_second] at minimal
  exact (not_lt_of_ge minimal) shorter

end WellNestedWordProblem.AnnulusSplitting.Tracks

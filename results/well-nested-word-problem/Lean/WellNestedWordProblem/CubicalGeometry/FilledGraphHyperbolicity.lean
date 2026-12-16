import WellNestedWordProblem.CubicalGeometry.FilledWallProximity
import WellNestedWordProblem.MalnormalSpecialQuotients.ConvexOrbitStabilizer
import WellNestedWordProblem.MalnormalSpecialQuotients.CoarseHyperbolicity

/-! The actual filled graph is hyperbolic by comparing it with
a proper hyperbolic word metric on the filled group. The comparison
only uses its isometric, proper and cocompact vertex action. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.RayBoundary WellNestedWordProblem.Geometry.TriangleCore
noncomputable section

variable {A X : Type} [Group A] [MulAction A X] {d : Distance A} {D : Distance X}

theorem proper_cocompact_orbit_metric_control (o : X)
    (geoG : Geodesic d) (geoX : Geodesic D)
    (left : ∀ g x y : A,d.d (g*x) (g*y)=d.d x y)
    (isometric : ∀ (g : A) x y,D.d (g • x) (g • y)=D.d x y)
    (bank : HasOrbitBank (⊤ : Subgroup A) (Set.univ : Set X))
    (proper : ∀ r,{g : A | D.d o (g • o) ≤ r}.Finite)
    (finite : {g : A | d.d 1 g ≤ 1}.Finite) :
    ∃ f : X→A,Nonempty (MetricControl D d f) := by
  classical
  obtain ⟨R,near⟩ := finite_orbit_bank_has_uniform_distance_to_orbit isometric _ _ o bank
  have each (x : X) : ∃ g : A,D.d x (g • o)≤R := by
    obtain ⟨g,_,distance⟩ := near x (Set.mem_univ _)
    exact ⟨g,distance⟩
  choose f nearOrbit using each
  obtain ⟨B,short⟩ := orbit_properness_has_uniform_word_bounds o isometric left proper (2*R+1)
  obtain ⟨L,lip⟩ := orbit_lipschitz_of_finite_unit_ball o geoG isometric left finite
  have near_le (x y : X) (unit : D.d x y≤1) : d.d (f x) (f y)≤B := by
    apply short
    have one := D.triangle (f x • o) x y
    have two := D.triangle (f x • o) y (f y • o)
    rw [D.symm (f x • o) x] at one
    have first := nearOrbit x
    have last := nearOrbit y
    omega
  refine ⟨f,⟨⟨B,L+2*R,?_,?_⟩⟩⟩
  · intro x y
    obtain ⟨p,start,finish,len⟩ := geoX x y
    have bound (i : ℕ) (hi : i≤p.n) : d.d (f x) (f (p.v i))≤B*i := by
      induction i with
      | zero =>
        change d.d (f x) (f p.first)≤B*0
        rw [start,d.refl,Nat.mul_zero]
      | succ j ih =>
        have edge : D.d (p.v j) (p.v (j+1))≤1 := by rw [p.iso j (j+1) (by omega) hi]; omega
        calc
          _ ≤ d.d (f x) (f (p.v j))+d.d (f (p.v j)) (f (p.v (j+1))) := d.triangle ..
          _ ≤ B*j+B := Nat.add_le_add (ih (by omega)) (near_le _ _ edge)
          _ = B*(j+1) := (Nat.mul_succ B j).symm
    have last := bound p.n le_rfl
    change d.d (f x) (f p.last)≤B*p.n at last
    rwa [finish,len] at last
  · intro x y
    have one := D.triangle x (f x • o) (f y • o)
    have two := D.triangle x (f y • o) y
    have first := nearOrbit x
    have last := nearOrbit y
    have step := lip (f x) (f y)
    rw [D.symm (f y • o) y] at two
    have bound : D.d x y≤L*d.d (f x) (f y)+2*R := by omega
    exact bound.trans (by
      rw [Nat.add_mul, Nat.mul_add L]
      have prod : 2*R≤2*R*(d.d (f x) (f y)+1) := by
        exact Nat.le_mul_of_pos_right _ (by omega)
      omega)

end
end WellNestedWordProblem.MalnormalSpecialQuotients

namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G : Type} [GroupLaw G] {seeds : List (Set G)} (disc : Discrete seeds) (K : Subgroup G)
variable [K.Normal] (loops : CubicalOrbitLoops seeds disc K)

theorem filled_graph_hyperbolic (L : LocalFamily seeds)
    (images : ∀ c : Finset (Orientation seeds),Good c → Finite ((stabilizer c).map (QuotientGroup.mk' K)))
    (d : Distance (G⧸K)) (C : ℕ) (hyperbolic : WellNestedWordProblem.Geometry.Rips.FourPoint d C) (geodesic : Geodesic d)
    (left : ∀ g x y : G⧸K,d.d (g*x) (g*y)=d.d x y)
    (finite : {g : G⧸K | d.d 1 g ≤ 1}.Finite) :
    ∃ J,WellNestedWordProblem.Geometry.Rips.FourPoint (filledMetric disc K loops) J := by
  let _ := filledOrbitGroupAction disc K
  let o := filledVertex disc K ⟨principal seeds 1,SimpleGraph.Reachable.rfl⟩
  obtain ⟨f,⟨control⟩⟩ := proper_cocompact_orbit_metric_control o geodesic
    (filled_metric_geodesic disc K loops) left (filled_metric_action_isometric disc K loops)
    (filled_vertices_have_finite_orbit_bank disc K L) (filled_metric_action_proper disc K loops L images o) finite
  exact Tracking.hyperbolic_pullback (filled_metric_geodesic disc K loops) geodesic control C hyperbolic

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_graph_hyperbolic

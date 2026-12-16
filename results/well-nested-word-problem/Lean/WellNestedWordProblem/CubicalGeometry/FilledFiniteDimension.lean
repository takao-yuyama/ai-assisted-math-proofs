import WellNestedWordProblem.CubicalGeometry.FilledWallDimension
import WellNestedWordProblem.CubicalGeometry.FilledWallProximity

/-! Flag lifts of link cliques are bounded by the size of an
original cell. The finite set of original cell orbits thus
gives a rank bound for the filled graph. The graph and its
set of walls are also countable. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.CubicalGeometry.LinkOrbit
attribute [local instance] Electric.Combing.toGroup
open scoped Classical
noncomputable section

variable {G : Type} [GroupLaw G] {seeds : List (Set G)} (disc : Discrete seeds) (K : Subgroup G)

theorem filled_corner_touch_in_orbit_link {x y : FilledOrbitGerm disc K}
    (touch : FilledCornerTouch disc K x y) :
    let _ := germAction disc
    Edge K (germGraph seeds) x y := by
  let _ := germAction disc
  obtain ⟨_,_,u,a,b,v,ua,av,ub,bv,different,away,rfl,_,rfl,_⟩ := touch
  exact ⟨⟨u,a,ua⟩,⟨u,b,ub⟩,rfl,rfl,rfl,different,v,away,av,bv⟩

theorem filled_ambient_clique_rank_bounded (L : LocalFamily seeds) (flag : OrbitLinkFlag seeds disc K)
    (A : Finset (FilledOrbitGerm disc K))
    (clique : ∀ x∈A,∀ y∈A,x≠y → FilledCornerTouch disc K x y) :
    A.card ≤ L.cells.sup Finset.card := by
  let _ := germAction disc
  by_cases inhabited : A.Nonempty
  · obtain ⟨a,anchor⟩ := inhabited
    obtain ⟨e,rfl⟩ := Quotient.mk_surjective a
    obtain ⟨c,cube,base,lift,_⟩ := flag A e anchor
      (fun x hx y hy ne=>filled_corner_touch_in_orbit_link disc K (clique x hx y hy ne))
    have lifts (i : A) := lift i.val i.property
    choose germ reads sameBase corner using lifts
    let tip (i : A) : c := ⟨(germ i).tip.val,corner i⟩
    have injective : Function.Injective tip := by
      intro i j eq
      have tips : (germ i).tip=(germ j).tip := Subtype.ext (congrArg (fun q : c=>q.val) eq)
      have same := Germ.ext' ((sameBase i).trans (sameBase j).symm) tips
      apply Subtype.ext
      exact (reads i).symm.trans ((congrArg (filledGerm disc K) same).trans (reads j))
    have small : A.card≤c.card := by
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective tip injective
    obtain ⟨g,inside⟩ := L.cover c (dual_cube_good_of_reachable_corner cube base)
    have injectiveChoice : Function.Injective (translateChoice (seeds:=seeds) g) := by
      intro x y eq
      simpa [translateChoice_mul] using congrArg (translateChoice g⁻¹) eq
    exact small.trans ((Finset.card_image_of_injective c injectiveChoice).symm.le.trans
      (Finset.le_sup (f:=Finset.card) inside))
  · simp [Finset.not_nonempty_iff_eq_empty.mp inhabited]

variable [K.Normal] (loops : CubicalOrbitLoops seeds disc K)
variable (images : ∀ c : Finset (Orientation seeds),Good c → Finite ((stabilizer c).map (QuotientGroup.mk' K)))

include images loops in
theorem filled_orbit_vertices_countable (L : LocalFamily seeds) : Countable (FilledOrbitVertex disc K) := by
  let root : FilledOrbitVertex disc K :=
    filledVertex disc K ⟨principal seeds 1,SimpleGraph.Reachable.rfl⟩
  let F (r : ℕ) := {y : FilledOrbitVertex disc K // (filledMetric disc K loops).d root y ≤ r}
  let _ (r : ℕ) : Finite (F r) := (filled_metric_ball_finite disc K loops L images root r).to_subtype
  let project (p : Σ r : ℕ,F r) := p.2.val
  exact (show Function.Surjective project from fun x=>⟨⟨(filledMetric disc K loops).d root x,x,le_rfl⟩,rfl⟩).countable

include images loops in
theorem filled_germs_countable (L : LocalFamily seeds)
    (geometry : FilledSquareGeometry disc K) (embed : CellsEmbedded seeds K) :
    Countable (FilledOrbitGerm disc K) := by
  let _ := filled_orbit_vertices_countable disc K loops images L
  let endpts (e : FilledOrbitGerm disc K) := (filledGermSource disc K e,filledGermTarget disc K e)
  exact (show Function.Injective endpts from fun _ _ eq=>filled_germs_same_endpoints disc K geometry embed loops
    (congrArg Prod.fst eq) (congrArg Prod.snd eq)).countable

include images in
theorem filled_walls_countable (L : LocalFamily seeds)
    (geometry : FilledSquareGeometry disc K) (embed : CellsEmbedded seeds K) :
    Countable (FilledWall disc K loops) := by
  let _ := filled_germs_countable disc K loops images L geometry embed
  apply Function.Surjective.countable (f:=filledWallOfGerm disc K loops)
  intro w
  obtain ⟨u,rfl⟩ := Quotient.mk_surjective w
  obtain ⟨f,read⟩ := u.property
  exact ⟨f,congrArg (unorientedFilledWall disc K loops) (Subtype.ext read)⟩

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_ambient_clique_rank_bounded
#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_walls_countable

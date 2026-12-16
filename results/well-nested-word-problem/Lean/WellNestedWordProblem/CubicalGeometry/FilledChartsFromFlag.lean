import WellNestedWordProblem.CubicalGeometry.FilledCubeChart
import WellNestedWordProblem.CubicalGeometry.CliqueUniqueness
import WellNestedWordProblem.CubicalGeometry.CrossingWallCorners

/-! The flag-link and clique-uniqueness conclusions of the
all-height filling suffice for the same Boolean charts and
unique square completions. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.CubicalGeometry.LinkOrbit WellNestedWordProblem.CubicalGeometry.LinkProducts
attribute [local instance] Electric.Combing.toGroup
open scoped Classical
noncomputable section

variable {G : Type} [GroupLaw G] {seeds : List (Set G)} (disc : Discrete seeds) (K : Subgroup G)

theorem orbit_corner_alignment_of_unique_cliques (cliques : (germSystem disc).UniqueClique K 2) :
    OrbitCornerAlignment disc K := by
  let _ := germAction disc
  intro a b c d ab cd ac bd
  let first (i : Fin 2) : Germ seeds := if i=0 then a else b
  let last (i : Fin 2) : Germ seeds := if i=0 then c else d
  have adjacentPair (u v : Germ seeds) (edge : (germGraph seeds).Adj u v)
      (i j : Fin 2) (ne : i≠j) :
      (germGraph seeds).Adj (if i=0 then u else v) (if j=0 then u else v) := by
    fin_cases i <;> fin_cases j <;> simp_all [edge.symm]
  have reads (i : Fin 2) : filledGerm disc K (first i)=filledGerm disc K (last i) := by
    fin_cases i
    · simpa [first,last] using ac
    · simpa [first,last] using bd
  have related (i : Fin 2) : Related K (first i) (last i) := by
    obtain ⟨k,eq⟩ := Quotient.exact (reads i).symm
    exact ⟨k.val,k.property,eq⟩
  obtain ⟨g,inK,match_⟩ := cliques first last (adjacentPair a b ab) (adjacentPair c d cd) related
  refine ⟨⟨g,inK⟩,?_,?_⟩
  · have hit := match_ (0 : Fin 2)
    change g • first 0=last 0 at hit
    simpa [first,last] using hit
  · have hit := match_ (1 : Fin 2)
    change g • first 1=last 1 at hit
    simpa [first,last] using hit

private theorem square_in_link_from_common_cube {c : Finset (Orientation seeds)} (good : IsDualCube c)
    {x y z : Vertices seeds} (xy : (dualGraph seeds).Adj x.val y.val) (xz : (dualGraph seeds).Adj x.val z.val)
    (hy : y.val∈c) (hz : z.val∈c) (ne : y≠z) :
    ∃ w : Vertices seeds,(dualGraph seeds).Adj y.val w.val ∧ (dualGraph seeds).Adj z.val w.val ∧ x≠w := by
  let U := discardedHalfspace xy
  let V := discardedHalfspace xz
  have different : U≠V := by
    intro same
    apply ne
    apply Subtype.ext
    apply Orientation.ext_chosen
    ext W
    rw [chosen_after_discard xy,chosen_after_discard xz,show discardedHalfspace xy=discardedHalfspace xz from same]
  have u : U∈x.val.chosen := (discarded_mem_of_edge xy).1
  have v : V∈x.val.chosen := (discarded_mem_of_edge xz).1
  have UWall := x.val.contained u
  have VWall := x.val.contained v
  have otherU : Uᶜ∈y.val.chosen := (y.val.opposite U UWall).mpr (discarded_mem_of_edge xy).2
  have otherV : Vᶜ∈z.val.chosen := (z.val.opposite V VWall).mpr (discarded_mem_of_edge xz).2
  apply square_of_intersecting_opposite_choices xy xz different
  apply cube_pair good ⟨y.val,hy,otherU⟩ ⟨z.val,hz,otherV⟩
  intro eq
  have hit : Uᶜ=V := by simpa only [compl_compl] using eq
  exact (x.val.opposite U UWall).mp (hit.symm ▸ v) u

theorem filled_clique_has_boolean_chart_of_flag (flag : OrbitLinkFlag seeds disc K) (embed : CellsEmbedded seeds K)
    (A : Finset (FilledOrbitGerm disc K)) (e : Germ seeds) (anchor : filledGerm disc K e∈A) :
    let _ := germAction disc
    (∀ u∈A,∀ v∈A,u≠v → Edge K (germGraph seeds) u v) →
    ∃ C : FilledCubeChart disc K (fun i : A=>i.val),C.vertex ∅=filledVertex disc K e.base := by
  let _ := germAction disc
  dsimp only
  intro pairwise
  obtain ⟨c,cube,_,lift,_⟩ := flag A e anchor pairwise
  have choice (i : A) := lift i.val i.property
  let f (i : A) := (choice i).choose
  have data_ (i : A) := (choice i).choose_spec
  have base (i : A) : (f i).base=e.base := (data_ i).2.1
  have projected (i : A) : filledGerm disc K (f i)=i.val := (data_ i).1
  apply filled_boolean_chart_of_lifted_directions disc K embed A e f projected base
  intro i j different
  have sameBase := (base i).trans (base j).symm
  have other : (f i).tip≠(f j).tip := by
    intro eq
    have too := congrArg (filledGerm disc K) (Germ.ext' sameBase eq)
    exact different (Subtype.ext ((projected i).symm.trans (too.trans (projected j))))
  have second : (dualGraph seeds).Adj (f i).base.val (f j).tip.val := sameBase.symm ▸ (f j).edge
  obtain ⟨w,one,two,apart⟩ :=
    square_in_link_from_common_cube cube (f i).edge second (data_ i).2.2 (data_ j).2.2 other
  exact ⟨sameBase,other,w,apart,one,two⟩

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_clique_has_boolean_chart_of_flag
#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.orbit_corner_alignment_of_unique_cliques

import WellNestedWordProblem.MalnormalSpecialQuotients.ConvexDualDevelopment
import WellNestedWordProblem.MalnormalSpecialQuotients.WallHalfspacesFromDistances

/-! The special development of a convex chamber preserves
distances and the physical cut at every oriented edge. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
open WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.Hull WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G L V : Type} [GroupLaw G] {seeds : List (Set G)}
variable {S : Set (Vertices seeds)} {E : L→L→Prop} {Y : Local E V} {o : V}

theorem dual_halfspace_at_edge_is_closer_side
    {u v : Vertices seeds} (e : (dualGraph seeds).Adj u.val v.val) (x : Vertices seeds) :
    discardedHalfspace e∈x.val.chosen ↔
      (regionDistance (principal seeds 1)).d x u<(regionDistance (principal seeds 1)).d x v := by
  let c := majority u.val v.val x.val
  have before : Between u.val c v.val := between_of_choices _ _ _ e.reachable
    (fun _ h=>Or.inl h) (by intro U; change (_ ∧ _ ∨ _ ∧ _ ∨ _ ∧ _) → _ ∨ _; tauto)
  have ux : (dualGraph seeds).Reachable x.val u.val := x.property.symm.trans u.property
  have xv : (dualGraph seeds).Reachable x.val v.val := x.property.symm.trans v.property
  have toU : Between x.val c u.val := between_of_choices _ _ _ ux
    (fun _ h=>.inr (.inl ⟨h.2,h.1⟩)) (by intro U; change (_ ∧ _ ∨ _ ∧ _ ∨ _ ∧ _) → _ ∨ _; tauto)
  have toV : Between x.val c v.val := between_of_choices _ _ _ xv
    (fun _ h=>.inr (.inr ⟨h.2,h.1⟩)) (by intro U; change (_ ∧ _ ∨ _ ∧ _ ∨ _ ∧ _) → _ ∨ _; tauto)
  have len := before.2.2
  have one := SimpleGraph.dist_eq_one_iff_adj.mpr e
  have options : c=u.val ∨ c=v.val := by
    rw [one] at len
    rcases (show (dualGraph seeds).dist u.val c=0 ∨ (dualGraph seeds).dist c v.val=0 by omega) with h|h
    · exact .inl (before.1.dist_eq_zero_iff.mp h).symm
    · exact .inr (before.2.1.dist_eq_zero_iff.mp h)
  have wall := discarded_mem_of_edge e
  have read : discardedHalfspace e∈c.chosen ↔ discardedHalfspace e∈x.val.chosen := by
    change (_ ∧ _ ∨ _ ∧ _ ∨ _ ∧ _) ↔ _
    tauto
  rcases options with h|h
  · have hu : discardedHalfspace e∈x.val.chosen := read.mp (h.symm ▸ wall.1)
    have length := toV.2.2
    rw [h,one] at length
    exact iff_of_true hu (by change (dualGraph seeds).dist x.val u.val<(dualGraph seeds).dist x.val v.val; omega)
  · have hv : discardedHalfspace e∉x.val.chosen := by
      intro yes
      have there := read.mpr yes
      rw [h] at there
      exact wall.2 there
    have length := toU.2.2
    rw [h,show (dualGraph seeds).dist v.val u.val=1 from SimpleGraph.dist_eq_one_iff_adj.mpr e.symm] at length
    exact iff_of_false hv (by change ¬(dualGraph seeds).dist x.val u.val<(dualGraph seeds).dist x.val v.val; omega)

private def chamberDistance (S : Set (Vertices seeds)) : Distance S where
  d x y := (regionDistance (principal seeds 1)).d x.val y.val
  refl x := (regionDistance (principal seeds 1)).refl x.val
  symm x y := (regionDistance (principal seeds 1)).symm x.val y.val
  triangle x y z := (regionDistance (principal seeds 1)).triangle x.val y.val z.val

private theorem chamber_geodesic (cv : Convex (regionDistance (principal seeds 1)) S) :
    Geodesic (chamberDistance S) := by
  intro x y
  let D := regionDistance (principal seeds 1)
  obtain ⟨p,first,last,length⟩ := region_geodesic (principal seeds 1) x.val y.val
  have stays (i : ℕ) (hi : i≤p.n) : p.v i∈S := by
    apply cv x.val x.property y.val y.property
    have start := p.from_first i hi
    have end_ := p.to_last i hi
    rw [first] at start
    rw [last] at end_
    change D.d x.val (p.v i)=i at start
    change D.d (p.v i) y.val=p.n-i at end_
    change p.n=D.d x.val y.val at length
    change D.d x.val (p.v i)+D.d (p.v i) y.val=D.d x.val y.val
    omega
  let q : Arc (chamberDistance S) := ⟨p.n,fun i=>⟨p.v (min i p.n),stays _ (Nat.min_le_right ..)⟩,by
    intro i j ij jn
    have il : i≤p.n := ij.trans jn
    change D.d (p.v (min i p.n)) (p.v (min j p.n))=j-i
    exact (Nat.min_eq_left il).symm ▸ (Nat.min_eq_left jn).symm ▸ p.iso i j ij jn⟩
  refine ⟨q,Subtype.ext ?_,Subtype.ext ?_,length⟩
  · change p.v (min 0 p.n)=x.val
    rw [Nat.zero_min]
    exact first
  · change p.v (min p.n p.n)=y.val
    rw [min_self]
    exact last

theorem developed_convex_chamber_chart_isometric
    (cv : Convex (regionDistance (principal seeds 1)) S) [Finite V]
    (chart : S≃sites Y o)
    (edges : ∀ x y, chamberAdj x y ↔ (metric Y o).d (chart x) (chart y)=1) :
    ∀ x y,(metric Y o).d (chart x) (chart y)=(regionDistance (principal seeds 1)).d x.val y.val := by
  let D := chamberDistance S
  let F := metric Y o
  have forward := unit_lipschitz (chamber_geodesic cv) chart 1 (fun x y h=>
    ((edges x y).mp (SimpleGraph.dist_eq_one_iff_adj.mp h)).le)
  have backward := unit_lipschitz (O:=D) (geodesic Y o) chart.symm 1 (fun x y h=>by
    have hits := (edges (chart.symm x) (chart.symm y)).mpr (by simpa only [chart.apply_symm_apply] using h)
    exact (SimpleGraph.dist_eq_one_iff_adj.mpr hits).le)
  intro x y
  have lo : D.d x y≤F.d (chart x) (chart y) := by
    simpa only [chart.symm_apply_apply,one_mul] using backward (chart x) (chart y)
  have hi : F.d (chart x) (chart y)≤D.d x y := by simpa only [one_mul] using forward x y
  exact Nat.le_antisymm hi lo

theorem developed_convex_chamber_chart_reads_halfspace [Fintype L] [Finite V]
    (ir : ∀ a,¬E a a) (chart : S≃sites Y o)
    (isometric : ∀ x y,(metric Y o).d (chart x) (chart y)=(regionDistance (principal seeds 1)).d x.val y.val)
    {u v : S} (e : chamberAdj u v) (d : ArtinDevelopedEdge Y o)
    (first : d.2.initial=chart u) (last : d.2.terminal=chart v) (x : S) :
    discardedHalfspace e∈x.val.val.chosen ↔
      developedArtinSign d.2.physicalWall (chart x)=developedArtinSign d.2.physicalWall d.2.initial := by
  rw [developed_artin_wall_side_is_closer_side ir d,first,last,isometric,isometric]
  exact dual_halfspace_at_edge_is_closer_side e x.val

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.developed_convex_chamber_chart_reads_halfspace

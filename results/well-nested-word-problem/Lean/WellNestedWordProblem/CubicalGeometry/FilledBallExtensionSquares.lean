import WellNestedWordProblem.CubicalGeometry.FilledBallExtensionEdges

/-! Lifting a square from the interior is preserved by adjoining
one layer. Two upward sides generate the same new corner.
A lower side reduces lifting to the preceding interior. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
attribute [local instance] Electric.Combing.toGroup
noncomputable section
open scoped Classical

variable {G : Type} [GroupLaw G] {seeds : List (Set G)} {disc : Discrete seeds} {K : Subgroup G}

namespace FilledBall

variable {n : ℕ} (B : FilledBall disc K n)
variable (geometry : FilledSquareGeometry disc K) (embed : CellsEmbedded seeds K)

private theorem lift_square_through_earlier_corner {x y z : B.Site}
    {a b a' b' : FilledOrbitGerm disc K} (depth : B.depth y+1<n)
    (xy : B.edge x a y) (xz : B.edge x b z) (square : FilledSquare disc K a b' b a') :
    ∃ w,B.edge y b' w ∧ B.edge z a' w := by
  have rotates := filled_square_rotate_corner disc K square
  have fromY : filledGermSource disc K b'=B.image y :=
    (filled_square_source_tip_agreement disc K square).2.2.1.symm.trans (B.target xy).symm
  obtain ⟨w,yw⟩ := B.full_inside y b' (by omega) fromY
  obtain ⟨u,xu,wu⟩ := B.square_inside depth (B.reverse xy) yw rotates
  have same : u=z := B.unique xu xz
  refine ⟨w,yw,?_⟩
  have back := B.reverse (same ▸ wu)
  simpa only [filled_germ_reverse_reverse] using back

include geometry embed in
private theorem outward_corner_missing
    {x y z : B.Site} {a b a' b' : FilledOrbitGerm disc K}
    (downX : B.depth x+1=n) (atY : B.depth y=n) (atZ : B.depth z=n)
    (xy : B.edge x a y) (xz : B.edge x b z) (square : FilledSquare disc K a b' b a') :
    ¬∃ w,B.edge y b' w := by
  rintro ⟨w,yw⟩
  have atW := (B.levels yw).resolve_left (fun h=>by have bound := B.bounded w; omega)
  have rotated := filled_square_rotate_corner disc K square
  have yx := B.reverse xy
  have different : x≠w := by
    intro same
    exact filled_square_initial_ne embed rotated (B.unique_label (same ▸ yx) yw)
  obtain ⟨u,p,q,xu,_,depthU,older⟩ :=
    B.descending_square yx yw different (downX.trans atY.symm) atW
  obtain ⟨eq,_⟩ := geometry.unique older rotated
  have same := B.unique (eq ▸ xu) xz
  have dEq := congrArg B.depth same
  omega

private theorem lift_square_at_last_old_interior
    {x y z : B.Site} {a b a' b' : FilledOrbitGerm disc K}
    (downX : B.depth x+1=n)
    (xy : B.edge x a y) (xz : B.edge x b z) (square : FilledSquare disc K a b' b a') :
    ∃ w : B.ExtendedSite geometry embed,
      B.extendedEdge geometry embed (.inl y) b' w ∧ B.extendedEdge geometry embed (.inl z) a' w := by
  rcases B.levels xy with upY|lowY
  · rcases B.levels xz with upZ|lowZ
    · have atY := upY.symm.trans downX
      have atZ := upZ.symm.trans downX
      have noY := B.outward_corner_missing geometry embed downX atY atZ xy xz square
      have noZ := B.outward_corner_missing geometry embed downX atZ atY xz xy (filled_square_swap_paths disc K square)
      have ends := filled_square_source_tip_agreement disc K square
      let p : B.Candidate := ⟨y,b',atY,ends.2.2.1.symm.trans (B.target xy).symm,noY⟩
      let q : B.Candidate := ⟨z,a',atZ,ends.2.2.2.symm.trans (B.target xz).symm,noZ⟩
      have same : B.newVertex geometry embed q=B.newVertex geometry embed p :=
        Quotient.sound (Or.inr ⟨x,b,a,xz,xy,downX,filled_square_swap_paths disc K square⟩)
      refine ⟨.inr (B.newVertex geometry embed p),B.extended_edge_to_new_of_candidate geometry embed p,?_⟩
      exact ⟨q,rfl,rfl,same⟩
    · obtain ⟨w,zw,yw⟩ := B.lift_square_through_earlier_corner (by omega) xz xy (filled_square_swap_paths disc K square)
      exact ⟨.inl w,yw,zw⟩
  · obtain ⟨w,yw,zw⟩ := B.lift_square_through_earlier_corner (by omega) xy xz square
    exact ⟨.inl w,yw,zw⟩

private theorem old_site_of_depth_lt {x : B.ExtendedSite geometry embed}
    (depth : B.extendedDepth geometry embed x<n+1) : ∃ x',x=.inl x' := by
  cases x with
  | inl x => exact ⟨x,rfl⟩
  | inr x => exact (Nat.lt_irrefl (n+1) depth).elim

private theorem old_neighbor_from_inside {x : B.Site} {y : B.ExtendedSite geometry embed} {e : FilledOrbitGerm disc K}
    (depth : B.depth x<n) (h : B.extendedEdge geometry embed (.inl x) e y) : ∃ v,y=.inl v ∧ B.edge x e v := by
  cases y with
  | inl y => exact ⟨y,rfl,h⟩
  | inr y =>
    obtain ⟨p,rfl,_,_⟩ := h
    rw [p.outer] at depth
    exact (Nat.lt_irrefl n depth).elim

theorem extended_square_inside {x y z : B.ExtendedSite geometry embed} {a b a' b' : FilledOrbitGerm disc K}
    (depth : B.extendedDepth geometry embed x+1<n+1)
    (xy : B.extendedEdge geometry embed x a y) (xz : B.extendedEdge geometry embed x b z)
    (square : FilledSquare disc K a b' b a') :
    ∃ w,B.extendedEdge geometry embed y b' w ∧ B.extendedEdge geometry embed z a' w := by
  obtain ⟨x,rfl⟩ := B.old_site_of_depth_lt geometry embed (by omega : B.extendedDepth geometry embed x<n+1)
  change B.depth x+1<n+1 at depth
  obtain ⟨y,rfl,yEdge⟩ := B.old_neighbor_from_inside geometry embed (by omega) xy
  obtain ⟨z,rfl,zEdge⟩ := B.old_neighbor_from_inside geometry embed (by omega) xz
  by_cases early : B.depth x+1<n
  · obtain ⟨w,e,f⟩ := B.square_inside early yEdge zEdge square
    exact ⟨.inl w,e,f⟩
  · exact B.lift_square_at_last_old_interior geometry embed (by omega) yEdge zEdge square

theorem extended_descending_square {x y z : B.ExtendedSite geometry embed} {a b : FilledOrbitGerm disc K}
    (xy : B.extendedEdge geometry embed x a y) (xz : B.extendedEdge geometry embed x b z) (different : y≠z)
    (downY : B.extendedDepth geometry embed y+1=B.extendedDepth geometry embed x)
    (downZ : B.extendedDepth geometry embed z+1=B.extendedDepth geometry embed x) :
    ∃ w p q,B.extendedEdge geometry embed y p w ∧ B.extendedEdge geometry embed z q w ∧
      B.extendedDepth geometry embed w+1=B.extendedDepth geometry embed y ∧ FilledSquare disc K a p b q := by
  have depthX := B.extended_depth_bound geometry embed x
  obtain ⟨y,rfl⟩ := B.old_site_of_depth_lt geometry embed (by omega : B.extendedDepth geometry embed y<n+1)
  obtain ⟨z,rfl⟩ := B.old_site_of_depth_lt geometry embed (by omega : B.extendedDepth geometry embed z<n+1)
  have ne : y≠z := fun same=>different (congrArg Sum.inl same)
  cases x with
  | inl x =>
    obtain ⟨w,p,q,yw,zw,depth,square⟩ := B.descending_square xy xz ne downY downZ
    exact ⟨.inl w,p,q,yw,zw,depth,square⟩
  | inr x =>
    obtain ⟨u,rfl,germU,atU⟩ := xy
    obtain ⟨v,rfl,germV,atV⟩ := xz
    have relates : B.SameNewVertex u v := Quotient.exact (atU.trans atV.symm)
    rcases relates with rfl|⟨w,p,q,wp,wq,low,square⟩
    · exact (ne rfl).elim
    · have back := reverse_two_opposite_paths square
      rw [germU,germV,filled_germ_reverse_reverse,filled_germ_reverse_reverse] at back
      refine ⟨.inl w,reverseFilledGerm disc K p,reverseFilledGerm disc K q,B.reverse wp,B.reverse wq,?_,back⟩
      exact low.trans u.outer.symm

def extend : FilledBall disc K (n+1) where
  Site := B.ExtendedSite geometry embed
  image := B.extendedImage geometry embed
  depth := B.extendedDepth geometry embed
  edge := B.extendedEdge geometry embed
  bounded := B.extended_depth_bound geometry embed
  source := B.extended_edge_source geometry embed
  target := B.extended_edge_target geometry embed
  reverse := B.extended_edge_reverses geometry embed
  levels := B.extended_edge_levels geometry embed
  unique := B.extended_edge_unique_target geometry embed
  unique_label := B.extended_parallel_edges_same_label geometry embed
  full_inside := B.extended_outgoing_exists geometry embed
  square_inside := B.extended_square_inside geometry embed
  descending_square := B.extended_descending_square geometry embed

def initial (root : FilledOrbitVertex disc K) : FilledBall disc K 0 where
  Site := PUnit
  image := fun _=>root
  depth := fun _=>0
  edge := fun _ _ _=>False
  bounded := fun _=>le_rfl
  source := False.elim
  target := False.elim
  reverse := False.elim
  levels := False.elim
  unique := fun no _=>no.elim
  unique_label := fun no _=>no.elim
  full_inside := fun _ _ no _=>(Nat.lt_irrefl 0 no).elim
  square_inside := fun _ no _ _=>no.elim
  descending_square := False.elim

end FilledBall

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.FilledBall.extend

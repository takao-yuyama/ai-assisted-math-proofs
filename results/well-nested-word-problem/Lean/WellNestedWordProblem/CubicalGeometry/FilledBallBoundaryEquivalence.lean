import WellNestedWordProblem.CubicalGeometry.FilledThreeSquareCorner

/-! In a labelled ball with square lifts in its interior, two
outgoing directions identify at the next radius exactly when
they bound a square with a common lower predecessor. The key
transitivity uses the three opposite faces of one cube. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G : Type} [GroupLaw G] {seeds : List (Set G)} (disc : Discrete seeds) (K : Subgroup G)

structure FilledBall (n : ℕ) where
  Site : Type
  image : Site→FilledOrbitVertex disc K
  depth : Site→ℕ
  edge : Site→FilledOrbitGerm disc K→Site→Prop
  bounded : ∀ x,depth x≤n
  source : ∀ {x e y},edge x e y → image x=filledGermSource disc K e
  target : ∀ {x e y},edge x e y → image y=filledGermTarget disc K e
  reverse : ∀ {x e y},edge x e y → edge y (reverseFilledGerm disc K e) x
  levels : ∀ {x e y},edge x e y → depth x+1=depth y ∨ depth y+1=depth x
  unique : ∀ {x e y z},edge x e y → edge x e z → y=z
  unique_label : ∀ {x e f y},edge x e y → edge x f y → e=f
  full_inside : ∀ x (e : FilledOrbitGerm disc K),depth x<n →
    filledGermSource disc K e=image x → ∃ y,edge x e y
  square_inside : ∀ {x y z a b a' b'},depth x+1<n → edge x a y → edge x b z →
    FilledSquare disc K a b' b a' → ∃ w,edge y b' w ∧ edge z a' w
  descending_square : ∀ {x y z a b},edge x a y → edge x b z → y≠z →
    depth y+1=depth x → depth z+1=depth x →
    ∃ w p q,edge y p w ∧ edge z q w ∧ depth w+1=depth y ∧ FilledSquare disc K a p b q

@[simp] theorem filled_germ_reverse_reverse (e : FilledOrbitGerm disc K) :
    reverseFilledGerm disc K (reverseFilledGerm disc K e)=e :=
  filled_germ_reverse_involutive disc K e

namespace FilledBall

variable {disc K} {n : ℕ} (B : FilledBall disc K n)

@[ext] structure Candidate where
  parent : B.Site
  outgoing : FilledOrbitGerm disc K
  outer : B.depth parent=n
  source : filledGermSource disc K outgoing=B.image parent
  missing : ¬∃ y,B.edge parent outgoing y

def NeighborPort (x y : B.Candidate) : Prop :=
  ∃ (u : B.Site) (a b : FilledOrbitGerm disc K),
    B.edge u a x.parent ∧ B.edge u b y.parent ∧ B.depth u+1=n ∧
    FilledSquare disc K a x.outgoing b y.outgoing

def SameNewVertex (x y : B.Candidate) : Prop := x=y ∨ B.NeighborPort x y

private theorem neighbour_port_symm {x y : B.Candidate} (h : B.NeighborPort x y) :
    B.NeighborPort y x := by
  obtain ⟨u,a,b,left,right,higher,square⟩ := h
  exact ⟨u,b,a,right,left,higher,filled_square_swap_paths disc K square⟩

theorem reverse_two_opposite_paths {a b c d : FilledOrbitGerm disc K}
    (square : FilledSquare disc K a b c d) :
    FilledSquare disc K (reverseFilledGerm disc K b) (reverseFilledGerm disc K a)
      (reverseFilledGerm disc K d) (reverseFilledGerm disc K c) := by
  obtain ⟨x,y,z,w,xy,yw,xz,zw,ne,away,rfl,rfl,rfl,rfl⟩ := square
  exact ⟨w,y,z,x,yw.symm,xy.symm,zw.symm,xz.symm,ne,away.symm,rfl,rfl,rfl,rfl⟩

theorem same_new_vertex_trans (geometry : FilledSquareGeometry disc K) (embed : CellsEmbedded seeds K)
    {x y z : B.Candidate} (hxy : B.SameNewVertex x y) (hyz : B.SameNewVertex y z) :
    B.SameNewVertex x z := by
  rcases hxy with rfl|⟨u,a,b,ua,ub,loU,sqXY⟩
  · exact hyz
  rcases hyz with rfl|⟨v,c,d,vc,vd,loV,sqYZ⟩
  · exact .inr ⟨u,a,b,ua,ub,loU,sqXY⟩
  have first := filled_square_rotate_corner disc K (filled_square_swap_paths disc K sqXY)
  have last := filled_square_rotate_corner disc K sqYZ
  by_cases same : u=v
  · subst v
    obtain rfl : b=c := B.unique_label ub vc
    obtain ⟨equalOut,equalRev⟩ := geometry.unique first last
    exact .inl (Candidate.ext (B.unique ua (equalOut.symm ▸ vd))
      ((filled_germ_reverse_involutive disc K).injective equalRev))
  · have lowerU : B.depth u+1=B.depth y.parent := loU.trans y.outer.symm
    have lowerV : B.depth v+1=B.depth y.parent := loV.trans y.outer.symm
    obtain ⟨r,p,q,up,vq,rd,lower⟩ :=
      B.descending_square (B.reverse ub) (B.reverse vc) same lowerU lowerV
    obtain ⟨rt,xt,zt,sqU,sqV,sqT⟩ := filled_three_square_corners_complete_of_geometry disc K geometry embed lower first last
    have inside : B.depth r+1<n := by omega
    have rotatedU := filled_square_rotate_corner disc K sqU
    have rotatedV := filled_square_rotate_corner disc K sqV
    have sr : filledGermSource disc K rt=B.image r :=
      (filled_square_source_tip_agreement disc K rotatedU).1.symm.trans (B.source (B.reverse up)).symm
    obtain ⟨t,atT⟩ := B.full_inside r rt (by omega) sr
    obtain ⟨x',newUx,newTx⟩ := B.square_inside inside (B.reverse up) atT rotatedU
    obtain ⟨z',newVz,newTz⟩ := B.square_inside inside (B.reverse vq) atT rotatedV
    have sameX := B.unique newUx ua
    have sameZ := B.unique newVz vd
    have xt' : B.edge t (reverseFilledGerm disc K xt) x.parent := sameX ▸ newTx
    have zt' : B.edge t (reverseFilledGerm disc K zt) z.parent := sameZ ▸ newTz
    have depthT : B.depth t+1=n := by
      have r_t := B.levels atT
      have t_x := B.levels xt'
      rw [x.outer] at t_x
      omega
    have top := reverse_two_opposite_paths sqT
    have finish : FilledSquare disc K (reverseFilledGerm disc K xt) x.outgoing
        (reverseFilledGerm disc K zt) z.outgoing := by
      simpa only [filled_germ_reverse_reverse] using top
    exact .inr ⟨t,_,_,xt',zt',depthT,finish⟩

def boundarySetoid (geometry : FilledSquareGeometry disc K) (embed : CellsEmbedded seeds K) : Setoid B.Candidate where
  r := B.SameNewVertex
  iseqv := ⟨fun _=>.inl rfl,
    fun h=>h.elim (fun e=>.inl e.symm) (fun p=>.inr (B.neighbour_port_symm p)),
    fun p q=>B.same_new_vertex_trans geometry embed p q⟩

end FilledBall

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.FilledBall.same_new_vertex_trans

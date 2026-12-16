import WellNestedWordProblem.MalnormalSpecialQuotients.CubicalHullOrbits

/-! In the wall dual, thickening a quasiconvex set preserves
interval quasiconvexity. The median with the two chosen
nearby endpoints moves a point by at most twice the radius. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Hull
open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls
attribute [local instance] Electric.Combing.toGroup
variable {G:Type} [GroupLaw G] {seeds:List (Set G)}

def thick (Y:Set (V seeds)) (R:Nat):Set (V seeds):={x|∃y∈Y,x∈ball y R}

theorem into_thick (Y:Set (V seeds)) (R:Nat):Y⊆thick Y R:=fun x hx=>⟨x,hx,.refl _,by simp⟩

theorem nearby_median (a b x y u:V seeds) (R:Nat) (nearX:x∈ball a R) (nearY:y∈ball b R)
    (bt:Between x u y):∃m:V seeds,Between a m b ∧ u∈ball m (2*R):=by
  let X:=dualGraph seeds
  have path:X.Reachable a b:=nearX.1.trans (bt.1.trans (bt.2.1.trans nearY.1.symm))
  obtain ⟨m,⟨ab,bu,ua⟩,_⟩:=median a b u path (nearY.1.trans bt.2.1.symm)
  refine ⟨m,ab,ua.1.symm,?_⟩
  have h1:X.dist a u≤X.dist a x+X.dist x u:=nearX.1.dist_triangle_left u
  have h2:X.dist u b≤X.dist u y+X.dist y b:=nearY.1.symm.dist_triangle_right u
  have h3:X.dist x y≤X.dist x a+X.dist a y:=nearX.1.symm.dist_triangle_left y
  have h4:X.dist a y≤X.dist a b+X.dist b y:=nearY.1.dist_triangle_right a
  have ax:X.dist a x≤R:=nearX.2
  have by_:X.dist b y≤R:=nearY.2
  have xy:=bt.2.2
  have one:=ab.2.2
  have two:=bu.2.2
  have three:=ua.2.2
  change X.dist m u≤2*R
  change X.dist x u+X.dist u y=X.dist x y at xy
  change X.dist a m+X.dist m b=X.dist a b at one
  change X.dist b m+X.dist m u=X.dist b u at two
  change X.dist u m+X.dist m a=X.dist u a at three
  rw [X.dist_comm (u:=y) (v:=b)] at h2
  rw [X.dist_comm (u:=x) (v:=a)] at h3
  rw [X.dist_comm (u:=b) (v:=m),X.dist_comm (u:=b) (v:=u)] at two
  rw [X.dist_comm (u:=u) (v:=m),X.dist_comm (u:=m) (v:=a),X.dist_comm (u:=u) (v:=a)] at three
  omega

theorem thick_interval (Y:Set (V seeds)) (D R:Nat) (qc:IntervalClose Y D):IntervalClose (thick Y R) (D+2*R):=by
  intro x hx y hy u bt
  obtain ⟨a,ha,xa⟩:=hx
  obtain ⟨b,hb,yb⟩:=hy
  obtain ⟨m,am,um⟩:=nearby_median a b x y u R xa yb bt
  obtain ⟨z,hz,reach,short⟩:=qc a ha b hb m am
  refine ⟨z,into_thick Y R hz,um.1.symm.trans reach,?_⟩
  have one:=um.1.symm.dist_triangle_left z
  have two:=um.2
  rw [SimpleGraph.dist_comm (u:=m) (v:=u)] at two
  omega

#print axioms thick_interval
end WellNestedWordProblem.MalnormalSpecialQuotients.Hull


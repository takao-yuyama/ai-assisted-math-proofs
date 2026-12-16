import WellNestedWordProblem.MalnormalSpecialQuotients.OrbitEdgesInCarriers

/-! In a based cover with no short vertex displacement, a walk
in the intersection of elevated embedded carriers lifts into
their actual based intersection. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore
open scoped Pointwise
noncomputable section

variable {G L V I : Type} [Group G] {E : L→L→Prop}
variable (X : Local E V) (o : V) [MulAction G (sites X o)]

theorem connected_based_orbit_intersection_is_physical
    (iso : ∀ (g : G) (x y : sites X o), (metric X o).d (g • x) (g • y)=(metric X o).d x y)
    (separate : ∀ (x : sites X o) (g : G), (metric X o).d x (g • x)≤2 → g • x=x)
    (A : I→Set (sites X o)) (b : sites X o) (base : ∀ i, b∈A i)
    (safe : ∀ i (g : G), ∀ x∈A i, ∀ y∈A i, (metric X o).d x (g • y)≤1 → g • A i=A i) :
    let z := vertex (V := sites X o) G
    let P := ⋂ i, z '' A i
    (((developedGraph X o).map z).induce P).Preconnected →
      P=z '' (⋂ i, A i) := by
  let z := vertex (V := sites X o) G
  let P := ⋂ i, z '' A i
  let Y := ((developedGraph X o).map z).induce P
  change Y.Preconnected → P=z '' (⋂ i, A i)
  intro connected
  let start : P := ⟨z b,Set.mem_iInter.mpr (fun i => ⟨b,base i,rfl⟩)⟩
  have same_next (x v w : sites X o) (uv : (developedGraph X o).Adj x v)
      (uw : (developedGraph X o).Adj x w) (read : z v=z w) : v=w := by
    obtain ⟨g,move⟩ := Quotient.exact read.symm
    change g • v=w at move
    have l : (metric X o).d v x=1 := ((metric X o).symm v x).trans uv
    have r : (metric X o).d x w=1 := uw
    have tri := (metric X o).triangle v x w
    have bound : (metric X o).d v (g • v)≤2 := by rw [move]; omega
    exact (separate v g bound).symm.trans move
  have next {u v : P} (adj : Y.Adj u v) (x : sites X o) (hx : x∈⋂ i, A i) (read : z x=u.val) :
      ∃ y∈⋂ i, A i, z y=v.val := by
    obtain ⟨_,a,b,ab,ra,rb⟩ := (SimpleGraph.map_adj' z (developedGraph X o) u.val v.val).mp adj
    obtain ⟨g,out⟩ := Quotient.exact (read.trans ra.symm)
    change g • a=x at out
    let y := g • b
    have near : (developedGraph X o).Adj x y := by
      change (metric X o).d x (g • b)=1
      rw [←out,iso]
      exact ab
    have yRead : z y=v.val := (vertex_smul g b).trans rb
    refine ⟨y,Set.mem_iInter.mpr ?_,yRead⟩
    intro i
    obtain ⟨c,hc,readC⟩ := Set.mem_iInter.mp v.property i
    have edge : ((developedGraph X o).map z).Adj (z x) (z c) := by
      rw [read,readC]
      exact adj
    obtain ⟨p,hp,projP,xp⟩ := lift_induced_orbit_edge X o iso (A i) (safe i)
      (Set.mem_iInter.mp hx i) hc edge
    exact (same_next x p y xp near (projP.trans (readC.trans yRead.symm))) ▸ hp
  have reach {u v : P} (p : Y.Walk u v) :
      (∃ x∈⋂ i, A i, z x=u.val) → (∃ y∈⋂ i, A i, z y=v.val) := by
    induction p with
    | nil => exact id
    | cons edge _ ih =>
      rintro ⟨x,hx,read⟩
      exact ih (next edge x hx read)
  apply Set.Subset.antisymm
  · intro v member
    obtain ⟨p⟩ := connected start ⟨v,member⟩
    exact reach p ⟨b,Set.mem_iInter.mpr base,rfl⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact Set.mem_iInter.mpr (fun i => ⟨x,Set.mem_iInter.mp hx i,rfl⟩)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.connected_based_orbit_intersection_is_physical

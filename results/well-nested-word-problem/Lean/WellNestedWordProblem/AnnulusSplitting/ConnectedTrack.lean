import WellNestedWordProblem.AnnulusSplitting.CyclicCocycleDescent
import WellNestedWordProblem.AnnulusSplitting.TrackComponents

/-! In a one-ended presentation cover, a finite cut with connected
sides yields a single midpoint track in the cyclic quotient. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set SimpleGraph WellNestedWordProblem.GraphEnds WNExternal.OpenAI.Polyhedron
open WNExternal.OpenAI.Polyhedron.Voltage (rightAct rightAct_mul rightAct_one)
open WellNestedWordProblem.AnnulusSplitting.Presentation
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary (OneEnded)

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusConnectedTrack {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} (v : Voltage K G) (a : G)

omit [Fintype V] [DecidableEq V] in
private theorem selectedCrossing_reverse (S : Set (V × Geometry.Schreier.Vertex a))
    (A : Set ((V × Geometry.Schreier.Vertex a) × (V × Geometry.Schreier.Vertex a))) (x y : V × Geometry.Schreier.Vertex a) :
    selectedCrossing S A y x = -selectedCrossing S A x y := by
  classical
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;>
    by_cases xy : (x,y) ∈ A <;> by_cases yx : (y,x) ∈ A <;>
    simp [selectedCrossing,hx,hy,xy,yx]

omit [Fintype V] in
noncomputable def componentCocycle {S : Set (V × Geometry.Schreier.Vertex a)}
    (C : (midpointGraph v a S).ConnectedComponent) : v.IntegralCocycle (Geometry.Schreier.Vertex a) where
  value := selectedCrossing S (componentCrossingEdges C)
  triangle := by
    intro i j k face t
    let f := selectedCrossing S (componentCrossingEdges C)
    have diag (x : V × Geometry.Schreier.Vertex a) : f x x = 0 := by
      classical
      by_cases h : x ∈ S <;> simp [f,selectedCrossing,h]
    change f (i,t) (j,rightAct (v.value i j) t) +
      f (j,rightAct (v.value i j) t) (k,rightAct (v.value i k) t) =
        f (i,t) (k,rightAct (v.value i k) t)
    by_cases ij : i = j
    · subst j
      rw [v.self,rightAct_one,diag,zero_add]
    by_cases jk : j = k
    · subst k
      rw [diag,add_zero]
    by_cases ik : i = k
    · subst k
      rw [v.self,rightAct_one,diag]
      change _ + selectedCrossing S (componentCrossingEdges C) _ _ = 0
      rw [selectedCrossing_reverse a S (componentCrossingEdges C) (i,t),
        show selectedCrossing S (componentCrossingEdges C) (i,t) _ = f (i,t) _ from rfl]
      exact add_neg_cancel _
    have pair {r s : V} (hr : r ∈ ({i,j,k} : Finset V)) (hs : s ∈ ({i,j,k} : Finset V)) :
        {r,s} ∈ K.faces := by
      apply (K.isRelLowerSet_faces face).2 _ (by simp)
      exact Finset.insert_subset_iff.mpr ⟨hr,Finset.singleton_subset_iff.mpr hs⟩
    let x := (i,t)
    let y := (j,rightAct (v.value i j) t)
    let z := (k,rightAct (v.value i k) t)
    have xy : (liftedGraph v a).Adj x y := ⟨⟨ij,pair (by simp [x]) (by simp [y])⟩,rfl⟩
    have xz : (liftedGraph v a).Adj x z := ⟨⟨ik,pair (by simp [x]) (by simp [z])⟩,rfl⟩
    have yz : (liftedGraph v a).Adj y z := by
      refine ⟨⟨jk,pair (by simp [y]) (by simp [z])⟩,?_⟩
      change rightAct (v.value j k) (rightAct (v.value i j) t) = rightAct (v.value i k) t
      rw [← rightAct_mul,v.triangle i j k face]
    have cancel := componentCrossing_on_face C xy yz xz.symm ⟨x,y,z,face,xy,yz,xz.symm,rfl⟩
    change f x y + f y z + selectedCrossing S (componentCrossingEdges C) z x = 0 at cancel
    rw [selectedCrossing_reverse a S (componentCrossingEdges C) x z] at cancel
    change f x y + f y z - f x z = 0 at cancel
    change f x y + f y z = f x z
    omega

omit [Fintype V] in
private theorem potential_constant_on_side {X : Type} {D : SimpleGraph X} {A : Set X}
    (height : X → ℤ) (constant : ∀ {x y}, D.Adj x y → x ∈ A → y ∈ A → height x = height y)
    {x y : A} (path : (D.induce A).Reachable x y) : height x.val = height y.val := by
  obtain ⟨p⟩ := path
  induction p with
  | nil => rfl
  | @cons u w z adj _ ih => exact (constant adj u.property w.property).trans ih

omit [Fintype V] in
private theorem componentCrossing_eq_zero_of_same_side {S : Set (V × Geometry.Schreier.Vertex a)}
    (C : (midpointGraph v a S).ConnectedComponent) {x y : V × Geometry.Schreier.Vertex a}
    (same : x ∈ S ↔ y ∈ S) : selectedCrossing S (componentCrossingEdges C) x y = 0 := by
  classical
  by_cases hx : x ∈ S
  · simp [selectedCrossing,hx,same.mp hx]
  · simp [selectedCrossing,hx,mt same.mpr hx]

/-- The crossed midpoints form a connected graph if the two sides of the
cut are connected. For one midpoint component, its cocycle has a
potential and that potential is constant on each side. Every crossing
of the cut must therefore belong to the same component. -/
theorem preconnected_midpointGraph_of_connected_sides
    [SimplyConnectedSpace (CosetCover v (1 : G))]
    (connected : (liftedGraph v (1 : G)).Preconnected)
    (oneEnd : Subsingleton (liftedGraph v (1 : G)).end)
    {S : Set (V × Geometry.Schreier.Vertex a)} (cut : FiniteCut (liftedGraph v a) S)
    (inside : ((liftedGraph v a).induce S).Preconnected)
    (outside : ((liftedGraph v a).induce Sᶜ).Preconnected) :
    (midpointGraph v a S).Preconnected := by
  intro p q
  let M := midpointGraph v a S
  let C := M.connectedComponentMk p
  let c := componentCocycle v a C
  obtain ⟨H,along⟩ := exists_potential_of_zero_on_connected_cut_side connected oneEnd cut inside c
    (fun _ hx hy => componentCrossing_eq_zero_of_same_side v a C (iff_of_true hx hy))
  have inner_eq {x y : V × Geometry.Schreier.Vertex a} (adj : (liftedGraph v a).Adj x y)
      (same : x ∈ S ↔ y ∈ S) : H x = H y := by
    have eq := along adj
    change selectedCrossing S (componentCrossingEdges C) x y = _ at eq
    rw [componentCrossing_eq_zero_of_same_side v a C same] at eq
    omega
  have left : H p.val.1 = H q.val.1 :=
    potential_constant_on_side H (fun adj hx hy => inner_eq adj (iff_of_true hx hy))
      (inside ⟨p.val.1,p.property.2.1⟩ ⟨q.val.1,q.property.2.1⟩)
  have right : H p.val.2 = H q.val.2 :=
    potential_constant_on_side H (fun adj hx hy => inner_eq adj (iff_of_false hx hy))
      (outside ⟨p.val.2,p.property.2.2⟩ ⟨q.val.2,q.property.2.2⟩)
  by_contra missing
  have pmem : p.val ∈ componentCrossingEdges C := (mem_componentCrossingEdges_iff C p).mpr rfl
  have qoff : q.val ∉ componentCrossingEdges C := fun h =>
    missing (ConnectedComponent.exact ((mem_componentCrossingEdges_iff C q).mp h))
  have first := along p.property.1
  have last := along q.property.1
  change selectedCrossing S (componentCrossingEdges C) p.val.1 p.val.2 = _ at first
  change selectedCrossing S (componentCrossingEdges C) q.val.1 q.val.2 = _ at last
  classical
  simp [selectedCrossing,p.property.2.1,p.property.2.2,pmem] at first
  simp [selectedCrossing,q.property.2.1,q.property.2.2,qoff] at last
  omega

variable {T : Type} {ev : T → G}

/-- The preceding criterion in the presentation cover of a one-ended
marked group. -/
theorem preconnected_midpointGraph_of_oneEnded
    (m : Marking ev) (oneEnd : OneEnded ev) [SimplyConnectedSpace (RegularCover v)]
    (connected : (baseGraph K).Preconnected) {b : V}
    (loops : ∀ t : T, ∃ p : (baseGraph K).Walk b b, walkValue v p = ev t)
    {S : Set (V × Geometry.Schreier.Vertex a)} (cut : FiniteCut (liftedGraph v a) S)
    (inside : ((liftedGraph v a).induce S).Preconnected)
    (outside : ((liftedGraph v a).induce Sᶜ).Preconnected) :
    (midpointGraph v a S).Preconnected := by
  let _ := identityCover_simplyConnected v
  exact preconnected_midpointGraph_of_connected_sides v a (liftedGraph_preconnected v 1 m connected loops)
    (identityCover_subsingleton_end v m oneEnd connected loops) cut inside outside

/-- A preconnected midpoint graph of a finite cut gives just one
geometric track, whose support is the entire half-level. -/
theorem exists_track_eq_halfLevel_of_preconnected {S : Set (V × Geometry.Schreier.Vertex a)}
    (cut : FiniteCut (liftedGraph v a) S) (connected : (liftedGraph v a).Preconnected)
    (midpoints : (midpointGraph v a S).Preconnected) :
    ∃ C : (midpointGraph v a S).ConnectedComponent, track v a C = halfLevel v a S := by
  obtain ⟨x,hx⟩ := cut.leftInfinite.nonempty
  obtain ⟨y,hy⟩ := cut.rightInfinite.nonempty
  obtain ⟨p⟩ := connected x y
  obtain ⟨d,_,start,stop⟩ := p.exists_boundary_dart S hx hy
  let e : CutEdge v a S := ⟨(d.fst,d.snd),d.adj,start,stop⟩
  let C := (midpointGraph v a S).connectedComponentMk e
  have all (B : (midpointGraph v a S).ConnectedComponent) : B = C :=
    B.ind (fun z => ConnectedComponent.sound (midpoints z e))
  refine ⟨C,Subset.antisymm (fun _ hp => hp.1) (fun z hz => ?_)⟩
  obtain ⟨B,hB⟩ := exists_track_of_halfLevel v a hz
  exact all B ▸ hB

end WellNestedWordProblem.AnnulusSplitting.Tracks

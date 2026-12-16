import WNEndsRaySelection

namespace WellNestedWordProblem.EndsEssentialTree
open MullerSchupp.CenterGeometry (Marking)
open MullerSchupp.Layers MullerSchupp.OptimalCutGeometry MullerSchupp.OptimalCutScore WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore Filter
attribute [local instance] WNPlane.projectInstance
variable {G T:Type} [Group G] {ev:T→G}

private theorem finite_component_boundary (m:Marking ev) {F:Set G} (fin:F.Finite) (start:G) :
    MullerSchupp.CutCard.Finite (Boundary (Edge ev) (fun g=>@decide (WalkIn (Edge ev) (fun z=>z∉F) start g) (Classical.propDecidable _))) := by
  classical
  let adj := fun x:G=>m.letters.map (fun a:T=>(x,x*ev a))
  let arcs := fin.toFinset.toList.flatMap adj
  have hit {x y:G} (hx:x∈F) (edge:Edge ev x y) : (x,y)∈arcs := by
    obtain ⟨a,e⟩ := edge
    refine List.mem_flatMap.mpr ⟨x,Finset.mem_toList.mpr (fin.mem_toFinset.mpr hx),?_⟩
    exact List.mem_map.mpr ⟨a,m.all a,Prod.ext rfl e.symm⟩
  refine ⟨arcs++arcs.map Prod.swap,?_⟩
  rintro ⟨x,y⟩ ⟨edge,diff⟩
  by_cases hx:x∈F
  · exact List.mem_append_left _ (hit hx edge)
  by_cases hy:y∈F
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨(y,x),hit hy (edge.reverse m),rfl⟩)
  apply False.elim
  apply diff
  have same : WalkIn (Edge ev) (fun z=>z∉F) start x ↔ WalkIn (Edge ev) (fun z=>z∉F) start y :=
    ⟨fun h=>.snoc h edge hy,fun h=>.snoc h (edge.reverse m) hx⟩
  simp only at *
  rw [propext same]

private theorem follows {F:Set G} (r:Ray (Edge ev)) {i j:Nat} (le:i ≤ j)
    (out:∀k,i ≤ k → r.pt k∉F) :
    WalkIn (Edge ev) (fun x=>x∉F) (r.pt i) (r.pt j) := by
  induction j,le using Nat.le_induction with
  | base => exact .nil (out _ le_rfl)
  | succ j le ih => exact .snoc ih (r.step j) (out _ (by omega))

theorem separating_rays (m:Marking ev) (fail:¬RayBoundary.OneEnded ev) :
    ∃(r s:Ray (Edge ev)) (f:G→Bool),MullerSchupp.CutCard.Finite (Boundary (Edge ev) f) ∧ Splits r s f := by
  classical
  unfold RayBoundary.OneEnded at fail
  push Not at fail
  obtain ⟨F,fin,bad⟩ := fail
  let O := wordDistance m
  let R := fin.toFinset.sup (fun g=>O.d 1 g)+1
  have out (g:G) (far:R ≤ O.d 1 g) : g∉F := by
    intro h
    have le := Finset.le_sup (f:=fun g=>O.d 1 g) (fin.mem_toFinset.mpr h)
    dsimp [R] at far; omega
  have pairs (n:Nat) : ∃x y:G,n ≤ O.d 1 x ∧ n ≤ O.d 1 y ∧ ¬WalkIn (Edge ev) (fun g=>g∉F) x y := by
    let ball := MullerSchupp.Treewidth.finiteBall m 1 n
    obtain ⟨x,hx,y,hy,sep⟩ := bad {g:G | g∈ball} ball.finite_toSet
    have far (g:G) (h:g∉ball) : n ≤ O.d 1 g := by
      by_contra! small
      exact h (MullerSchupp.Treewidth.contains_ball m 1 g n small.le)
    exact ⟨x,y,far x hx,far y hy,sep⟩
  choose x y farX farY diff using pairs
  choose a a0 ax al using fun n=>OrdinaryHyperbolicity.geodesic m 1 (x n)
  choose b b0 by' bl using fun n=>OrdinaryHyperbolicity.geodesic m 1 (y n)
  have la (n:Nat) : n ≤ (a n).n := (al n) ▸ farX n
  have lb (n:Nat) : n ≤ (b n).n := (bl n) ▸ farY n
  obtain ⟨r,rr,rhit⟩ := common_limit m a a0 la
  obtain ⟨s,rs,shit⟩ := common_limit m b b0 lb
  have never : ¬WalkIn (Edge ev) (fun z=>z∉F) (r.pt R) (s.pt R) := by
    intro bridge
    have large : ∀ᶠ n in (Ultrafilter.of (atTop:Filter Nat)),R ≤ n :=
      (eventually_ge_atTop R).filter_mono (Ultrafilter.of_le _)
    obtain ⟨n,hn,ha,hb⟩ := (large.and ((rhit R).and (shit R))).exists
    have l := interval_walk m (a n) (a0 n) out le_rfl (hn.trans (la n)) le_rfl
    have q := interval_walk m (b n) (b0 n) out le_rfl (hn.trans (lb n)) le_rfl
    rw [ha,show (a n).v (a n).n=x n from ax n] at l
    rw [hb,show (b n).v (b n).n=y n from by' n] at q
    exact diff n (((l.reverse (fun _ _ e=>e.reverse m)).trans bridge).trans q)
  let component (g:G) := WalkIn (Edge ev) (fun z=>z∉F) (r.pt R) g
  let f := fun g=>decide (component g)
  refine ⟨r,s,f,finite_component_boundary m fin _,true,⟨R,fun n hn=>?_⟩,⟨R,fun n hn=>?_⟩⟩
  · exact decide_eq_true (follows r hn (fun k hk=>out _ ((rr k).symm ▸ hk)))
  · have neg : ¬ component (s.pt n) := fun h=>never (h.trans
      ((follows s hn (fun k hk=>out _ ((rs k).symm ▸ hk))).reverse (fun _ _ e=>e.reverse m)))
    exact decide_eq_false neg

theorem tree_of_not_one_ended (m:Marking ev) (fail:¬RayBoundary.OneEnded ev) :
    ∃ k,∀p:MullerSchupp.NestedWallTree.Vertex (MullerSchupp.CayleyCutWalls.system (MullerSchupp.Structure.selected m k)),
      ¬∀g:G,MullerSchupp.NestedWallTree.move (MullerSchupp.CayleyCutWalls.invariant (MullerSchupp.Structure.selected m k)) g p = p := by
  obtain ⟨r,s,f,fin,sep⟩ := separating_rays m fail
  exact no_fixed m r s fin sep

end WellNestedWordProblem.EndsEssentialTree
#print axioms WellNestedWordProblem.EndsEssentialTree.tree_of_not_one_ended

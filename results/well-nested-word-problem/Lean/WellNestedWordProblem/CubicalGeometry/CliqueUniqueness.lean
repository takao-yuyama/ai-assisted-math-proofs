import WellNestedWordProblem.CubicalGeometry.AllHeightFlag

namespace WellNestedWordProblem.CubicalGeometry.LinkProducts.ActionGraph
variable {G:Type} [Group G] (A:ActionGraph G)
attribute [local instance] ActionGraph.action

/-- A single kernel element realizes a coordinatewise orbit
identification of two ordered cliques. -/
def UniqueClique (N:Subgroup G) (n:ℕ):Prop :=
  ∀a b:Fin n→A.V,(∀i j,i≠j→A.graph.Adj (a i) (a j)) →
    (∀i j,i≠j→A.graph.Adj (b i) (b j)) →
    (∀i,Related N (a i) (b i)) → ∃g∈N,∀i,g•a i=b i

theorem unique_all (N:Subgroup G) (n:ℕ)
    (safe:∀j,j<n→PolygonsLift (A.level j).graph N 3) : A.UniqueClique N n := by
  induction n generalizing A with
  | zero=>exact fun _ _ _ _ _=>⟨1,N.one_mem,fun i=>i.elim0⟩
  | succ n ih=>
    intro a b ca cb related
    by_cases empty:n=0
    · subst n
      obtain ⟨g,hg,hit⟩:=related 0
      exact ⟨g,hg,fun i=>by rwa [show i=0 from Fin.ext (by omega)]⟩
    let p (i:Fin n):A.links.V:=⟨(a 0,a i.succ),ca _ _ (Fin.succ_ne_zero _).symm⟩
    let q (i:Fin n):A.links.V:=⟨(b 0,b i.succ),cb _ _ (Fin.succ_ne_zero _).symm⟩
    have rel (i:Fin n):Related N (p i) (q i):=by
      obtain ⟨g,hg,l,r⟩:=digon (by decide : 2≤3) (safe 0 (by omega))
        (p i).property (q i).property (related 0) (related i.succ)
      exact ⟨g,hg,Subtype.ext (Prod.ext l r)⟩
    obtain ⟨g,hg,h⟩:=ih A.links (fun j hj=>safe (j+1) (by omega)) p q
      (fun i j ne=>⟨rfl,ca _ _ (fun eq=>ne (Fin.succ_inj.mp eq))⟩)
      (fun i j ne=>⟨rfl,cb _ _ (fun eq=>ne (Fin.succ_inj.mp eq))⟩) rel
    let o:Fin n:=⟨0,Nat.pos_of_ne_zero empty⟩
    exact ⟨g,hg,Fin.cases (congrArg (fun v:A.Arrow=>v.val.1) (h o))
      (fun i=>congrArg (fun v:A.Arrow=>v.val.2) (h i))⟩

end WellNestedWordProblem.CubicalGeometry.LinkProducts.ActionGraph

namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter
open WellNestedWordProblem.CubicalGeometry.Depth WellNestedWordProblem.CubicalGeometry.LinkProducts Classical
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.Quasiconvex
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {seeds:List (Set G)} {ev:T→G}

theorem all_height_unique_depth (m:Marking ev) (C:ℕ) (hyp:Rips.FourPoint (wordDistance m) C)
    (disc:Discrete seeds) (L:LocalFamily seeds) (qc:∀i:L.cells,∃Q,IsQuasiconvex m (pointGroup i.val) Q)
    (F:Family (fun i:L.cells=>pointGroup i.val)):
    ∃d:ℕ,∀{K:∀i:L.cells,Subgroup (pointGroup i.val)} {bad:∀c:F.configs,Finset (setwise G c.val)}
    (f:Filling F K bad),FillingWords.Deep m (fun c=>(f.N c).toSubgroup) d →
    ∀n,(germSystem disc).UniqueClique f.kernel n := by
  classical
  obtain ⟨D,bound⟩:=clique_bound disc L
  choose d lifts using fun k:ℕ=>frame_polygon_depth m C hyp disc L qc F k 3
  refine ⟨(Finset.range D).sup d,?_⟩
  intro K bad f deep n a b ha hb r
  have size:=bound n a ha
  apply (germSystem disc).unique_all f.kernel n _ a b ha hb r
  intro j hj
  exact lifts j f (deep.mono (Finset.le_sup (f:=d) (Finset.mem_range.mpr (Nat.lt_of_lt_of_le hj size))))

end WellNestedWordProblem.Geometry.Walls.CubicalCenter
#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.all_height_unique_depth

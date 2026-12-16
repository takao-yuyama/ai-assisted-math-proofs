import WellNestedWordProblem.CubicalGeometry.OrbitSmallPolygons
namespace WellNestedWordProblem.CubicalGeometry.LinkProducts
variable (G:Type) [Group G]

structure ActionGraph where
  V:Type
  graph:SimpleGraph V
  action:MulAction G V
  move:let _:=action; ∀g:G,∀{x y},graph.Adj x y → graph.Adj (g•x) (g•y)

namespace ActionGraph
variable {G} (A:ActionGraph G)
attribute [instance] ActionGraph.action

abbrev Arrow := {p:A.V×A.V // A.graph.Adj p.1 p.2}

def arrowGraph:SimpleGraph A.Arrow where
  Adj p q:=p.val.1=q.val.1 ∧ A.graph.Adj p.val.2 q.val.2
  symm:=⟨fun _ _ h=>⟨h.1.symm,h.2.symm⟩⟩
  loopless:=⟨fun _ h=>h.2.ne rfl⟩

@[instance_reducible] def arrowAction:MulAction G A.Arrow where
  smul g p:=⟨(g•p.val.1,g•p.val.2),A.move g p.property⟩
  one_smul _:=Subtype.ext (Prod.ext (one_smul ..) (one_smul ..))
  mul_smul _ _ _:=Subtype.ext (Prod.ext (mul_smul ..) (mul_smul ..))

def links:ActionGraph G where
  V:=A.Arrow
  graph:=A.arrowGraph
  action:=A.arrowAction
  move:=fun g _ _ h=>⟨congrArg (g•·) h.1,A.move g h.2⟩

def level (A:ActionGraph G) (k:ℕ):ActionGraph G :=
  match k with
  | 0=>A
  | n+1=>level A.links n

def OrbitAdj (N:Subgroup G) (x y:A.V):Prop:=∃k∈N,A.graph.Adj x (k•y)

theorem shifted_edge {N:Subgroup G} {a b:A.V} (edge:A.OrbitAdj N a b) {g h:G} (hg:g∈N) (hh:h∈N) :
    A.OrbitAdj N (g•a) (h•b) := by
  obtain ⟨k,hk,adj⟩:=edge
  exact ⟨g*k*h⁻¹,N.mul_mem (N.mul_mem hg hk) (N.inv_mem hh),by simpa [mul_smul] using A.move g adj⟩

/-- The neighbors of one orbit vertex are pairwise neighbors in its
orbit link whenever the three edge orbits can be realized on a
single triangle. The kernel need not act freely on germs. -/
theorem arrow_edge {N:Subgroup G} (safe:PolygonsLift A.graph N 3) {x y z:A.V}
    (p:A.graph.Adj x y) (q:A.graph.Adj x z) (side:A.OrbitAdj N y z) :
    A.links.OrbitAdj N ⟨(x,y),p⟩ ⟨(x,z),q⟩ := by
  obtain ⟨k,hk,adj⟩:=side
  obtain ⟨a,b,_,ab,_,⟨s,hs,sx,sy⟩,_,⟨u,hu,uz,ux⟩⟩:=
    triangle le_rfl safe A.move p adj q.symm (Related.refl y) ⟨k,hk,rfl⟩ (Related.refl x)
  refine ⟨s⁻¹*u,N.mul_mem (N.inv_mem hs) hu,?_,?_⟩
  · change x=(s⁻¹*u)•x
    calc
      x = s⁻¹•(s•x) := (inv_smul_smul ..).symm
      _ = (s⁻¹*u)•x := by rw [mul_smul,ux,sx]
  · change A.graph.Adj y ((s⁻¹*u)•z)
    have back:=A.move s⁻¹ ab
    rwa [←sy,←uz,inv_smul_smul,←mul_smul] at back

def LiftClique (N:Subgroup G) (n:ℕ):Prop:=
  ∀a:Fin n→A.V,(∀i j,i≠j→A.OrbitAdj N (a i) (a j)) →
  ∃v:Fin n→A.V,(∀i,Related N (a i) (v i)) ∧ ∀i j,i≠j→A.graph.Adj (v i) (v j)

/-- Triangle lifting in the successive links suffices to lift the
whole clique. This uses all links up to the requested dimension and
permits stabilizers acting nontrivially on the initial link. -/
theorem lift_all (N:Subgroup G) (n:ℕ)
    (safe:∀j,j<n→PolygonsLift (A.level j).graph N 3) : A.LiftClique N n := by
  induction n generalizing A with
  | zero=>exact fun a _=>⟨a,fun i=>i.elim0,fun i=>i.elim0⟩
  | succ n ih=>
    intro a edges
    by_cases empty:n=0
    · subst n; exact ⟨a,fun i=>Related.refl _,fun i j ne=>(ne (Fin.ext (by omega))).elim⟩
    let x:=a 0
    have first (i:Fin n):A.OrbitAdj N x (a i.succ):=edges _ _ (Fin.succ_ne_zero i).symm
    choose g ing near using first
    let b (i:Fin n):A.links.V:=⟨(x,g i•a i.succ),near i⟩
    have linked (i j:Fin n) (ne:i≠j):A.links.OrbitAdj N (b i) (b j):=
      A.arrow_edge (safe 0 (by omega)) _ _ (A.shifted_edge (edges _ _ (fun eq=>ne (Fin.succ_inj.mp eq))) (ing i) (ing j))
    obtain ⟨v,hit,close⟩:=ih A.links (fun j hj=>safe (j+1) (by omega)) b linked
    let o:Fin n:=⟨0,Nat.pos_of_ne_zero empty⟩
    let root: A.V:=(v o).val.1
    have same (i:Fin n):(v i).val.1=root:=by
      by_cases eq:i=o
      · rw [eq]
      · exact (close i o eq).1
    have rootHit:Related N x root:=by
      obtain ⟨k,hk,eq⟩:=hit o
      exact ⟨k,hk,congrArg (fun p:A.Arrow=>p.val.1) eq⟩
    let result:Fin (n+1)→A.V:=Fin.cases root (fun i=>(v i).val.2)
    refine ⟨result,?_,?_⟩
    · intro i; refine Fin.cases rootHit (fun j=>?_) i
      obtain ⟨k,hk,eq⟩:=hit j
      have moved:k•(g j•a j.succ)=(v j).val.2:=congrArg (fun p:A.Arrow=>p.val.2) eq
      exact ⟨k*g j,N.mul_mem hk (ing j),by simpa [result,mul_smul] using moved⟩
    · have adjacent (i:Fin n):A.graph.Adj root (result i.succ):= (same i) ▸ (v i).property
      intro i j; revert j
      refine Fin.cases ?_ (fun k=>?_) i
      · intro j; exact Fin.cases (fun ne=>(ne rfl).elim) (fun l _=>adjacent l) j
      · intro j; exact Fin.cases (fun _=>(adjacent k).symm) (fun l ne=>(close k l (fun eq=>ne (congrArg Fin.succ eq))).2) j

end ActionGraph
end WellNestedWordProblem.CubicalGeometry.LinkProducts
#print axioms WellNestedWordProblem.CubicalGeometry.LinkProducts.ActionGraph.lift_all

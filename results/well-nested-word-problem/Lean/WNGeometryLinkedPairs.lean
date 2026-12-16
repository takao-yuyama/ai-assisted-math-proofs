import WNGeometryCrossingMixedPairs

/-! In a connected family of crossing cut pairs, any two distinct
endpoints form a cut pair whenever the endpoints are not cut points
individually. The statement applies to rational pole pairs. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open Set
variable {X:Type} [TopologicalSpace X]

def PairwiseCuts (S:Set X):Prop:=
  ∀x∈S,∀y∈S,x≠y → ¬IsPreconnected ({x,y}:Set X)ᶜ

structure PoleCut (X:Type) [TopologicalSpace X] where
  p:X
  q:X
  ne:p≠q
  cut:¬IsPreconnected ({p,q}:Set X)ᶜ
  pNoncut:IsPreconnected ({p}:Set X)ᶜ
  qNoncut:IsPreconnected ({q}:Set X)ᶜ

def PoleCut.points (A:PoleCut X):Set X:={A.p,A.q}

def PoleCut.Linked (A B:PoleCut X):Prop:=
  Disjoint A.points B.points ∧ A.q∉connectedComponentIn B.pointsᶜ A.p

theorem PoleCut.reorder (A:PoleCut X) {z:X} (hz:z∈A.points):
    ∃w:X,A.points={z,w} ∧ z≠w ∧ IsPreconnected ({z}:Set X)ᶜ ∧ IsPreconnected ({w}:Set X)ᶜ := by
  rcases (show z=A.p ∨ z=A.q from hz) with rfl|rfl
  · exact ⟨A.q,rfl,A.ne,A.pNoncut,A.qNoncut⟩
  · exact ⟨A.p,by ext t; exact or_comm,A.ne.symm,A.qNoncut,A.pNoncut⟩

theorem PoleCut.pointwise (A:PoleCut X):PairwiseCuts A.points:=by
  intro z hz w hw ne
  obtain ⟨s,shape,_,_,_⟩:=A.reorder hz
  rw [shape] at hw
  rcases (show w=z ∨ w=s from hw) with e|e
  · exact (ne e.symm).elim
  · subst w; rw [←shape]; exact A.cut

variable [LocallyConnectedSpace X] [T1Space X]

private theorem crossing_extension (B:PoleCut X) (e w:X) (ew:e≠w) (away:e∉B.points) (aw:w∉B.points)
    (separate:w∉connectedComponentIn B.pointsᶜ e) (cut:¬IsPreconnected ({e,w}:Set X)ᶜ)
    (ee:IsPreconnected ({e}:Set X)ᶜ) (ww:IsPreconnected ({w}:Set X)ᶜ) (u:X) (hu:u∈B.points):
    ¬IsPreconnected ({e,u}:Set X)ᶜ:=by
  obtain ⟨v,shape,uv,uu,vv⟩:=B.reorder hu
  have dis:Disjoint B.points ({e,w}:Set X):=by
    apply Set.disjoint_left.mpr; intro z h j
    rcases (show z=e ∨ z=w from j) with rfl|rfl; exact away h; exact aw h
  have bcut:=B.cut; change ¬IsPreconnected B.pointsᶜ at bcut
  rw [shape] at dis separate bcut
  have first:=cross_sides dis cut (mixed_component_lands ew ee ww) separate
  have second:=cross_sides dis.symm bcut (mixed_component_lands uv uu vv) first.1
  exact mixed_pair_cut dis ew uv first second ee ww uu vv

theorem add_crossing_pair (B:PoleCut X) (S:Set X) (pairs:PairwiseCuts S)
    (noncut:∀e∈S,IsPreconnected ({e}:Set X)ᶜ) {c d:X} (cs:c∈S) (ds:d∈S)
    (away:c∉B.points) (ad:d∉B.points) (sep:d∉connectedComponentIn B.pointsᶜ c):
    PairwiseCuts (S∪B.points):=by
  classical
  have mixed (e:X) (es:e∈S) (u:X) (ub:u∈B.points) (ne:e≠u):¬IsPreconnected ({e,u}:Set X)ᶜ:=by
    by_cases eb:e∈B.points
    · exact B.pointwise e eb u ub ne
    have side:∃w∈S,w∉B.points ∧ w∉connectedComponentIn B.pointsᶜ e:=by
      by_cases hit:c∈connectedComponentIn B.pointsᶜ e
      · refine ⟨d,ds,ad,?_⟩; rw [connectedComponentIn_eq hit]; exact sep
      · exact ⟨c,cs,away,hit⟩
    obtain ⟨w,ws,aw,sep⟩:=side
    have ew:e≠w:=fun eq=>sep (eq ▸ mem_connectedComponentIn eb)
    exact crossing_extension B e w ew eb aw sep (pairs e es w ws ew) (noncut e es) (noncut w ws) u ub
  intro e whereE u whereU diff
  rcases whereE with es|eb <;> rcases whereU with us|ub
  · exact pairs e es u us diff
  · exact mixed e es u ub diff
  · have swap:({e,u}:Set X)={u,e}:=by ext z; exact or_comm
    rw [swap]; exact mixed u us e eb diff.symm
  · exact B.pointwise e eb u ub diff

theorem linked_chain (A B:PoleCut X) (link:Relation.ReflTransGen PoleCut.Linked A B):
    ∃S:Set X,A.points⊆S ∧ B.points⊆S ∧ PairwiseCuts S ∧ ∀e∈S,IsPreconnected ({e}:Set X)ᶜ:=by
  induction link with
  | refl =>
    exact ⟨A.points,Subset.rfl,Subset.rfl,A.pointwise,fun e he=>(A.reorder he).choose_spec.2.2.1⟩
  | @tail P Q path hit ih =>
    obtain ⟨S,a,p,good,nc⟩:=ih
    have pp:P.p∈P.points:=by simp [PoleCut.points]
    have pq:P.q∈P.points:=by simp [PoleCut.points]
    refine ⟨S∪Q.points,a.trans Set.subset_union_left,Set.subset_union_right,
      add_crossing_pair Q S good nc (p pp) (p pq) (Set.disjoint_left.mp hit.1 pp) (Set.disjoint_left.mp hit.1 pq) hit.2,?_⟩
    intro e he; exact he.elim (nc e) (fun h=>(Q.reorder h).choose_spec.2.2.1)

theorem PoleCut.linked_symm {A B:PoleCut X} (link:A.Linked B):B.Linked A:=by
  refine ⟨link.1.symm,?_⟩
  exact (cross_sides link.1.symm A.cut (mixed_component_lands A.ne A.pNoncut A.qNoncut) link.2).1

def componentEnds {I:Type} (P:I→PoleCut X) (i:I):Set X:=
  {z | ∃j,Relation.ReflTransGen (fun a b=>(P a).Linked (P b)) i j ∧ z∈(P j).points}

theorem component_pairwise {I:Type} (P:I→PoleCut X) (i:I):PairwiseCuts (componentEnds P i):=by
  have reverse {u v:I} (path:Relation.ReflTransGen (fun a b=>(P a).Linked (P b)) u v):
      Relation.ReflTransGen (fun a b=>(P a).Linked (P b)) v u:=by
    induction path with
    | refl => exact .refl
    | tail _ last ih => exact .head (PoleCut.linked_symm last) ih
  have forward {u v:I} (path:Relation.ReflTransGen (fun a b=>(P a).Linked (P b)) u v):
      Relation.ReflTransGen PoleCut.Linked (P u) (P v):=by
    induction path with
    | refl => exact .refl
    | tail _ e ih => exact .tail ih e
  rintro x ⟨j,path,hx⟩ y ⟨k,other,hy⟩ diff
  obtain ⟨S,jS,kS,pair,_⟩:=linked_chain _ _ (forward ((reverse path).trans other))
  exact pair x (jS hx) y (kS hy) diff

#print axioms component_pairwise
#print axioms linked_chain
end WellNestedWordProblem.Geometry.RayBoundary

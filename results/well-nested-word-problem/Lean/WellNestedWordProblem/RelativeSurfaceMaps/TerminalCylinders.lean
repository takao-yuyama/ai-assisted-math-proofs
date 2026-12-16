import WellNestedWordProblem.RelativeSurfaceMaps.CylinderQuotients
import WellNestedWordProblem.RelativeSurfaceMaps.QuotientGraphRank

namespace WellNestedWordProblem.RelativeSurfaceMaps.LeafQuotients
open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WNPlane WellNestedWordProblem.BassSerre WellNestedWordProblem.BassSerre.CyclicVertex WNPlane.FreeFactors
open WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree
attribute [local instance] WNPlane.projectInstance
variable {G V:Type} [Group G] {t:Rooted V} {a:Action G V t} (A:Atlas a)

abbrev CenterPorts:=(c:A.Center)×Ports A.domain c.val
def Proper (c:A.Center):Prop:=∃p:Ports A.domain c.val,(∀q,q=p) ∧ 1<A.edgeIndex c p

/-- A proper terminal cylinder contributes one finite cyclic free
factor. Different terminal cylinders may have coprime indices. -/
theorem proper_bound (s:Finset G) (dense:Subgroup.closure (s:Set G)=⊤):
    Nat.card {c:A.Center // Proper A c}≤2*s.card:=by
  classical
  let keep (v:Orbit a):Prop:=∃h:A.side v=false,Proper A ⟨v,h⟩
  let center (i:{v // keep v}):A.Center:=⟨i.val,i.property.choose⟩
  have active (i:{v // keep v}):Proper A (center i):=i.property.choose_spec
  let port (i:{v // keep v}):Ports A.domain i.val:=(active i).choose
  let size (i:{v // keep v}):=A.edgeIndex (center i) (port i)
  have bound:=indexed_centers A keep (fun i=>i.property.choose) size (fun i=>(active i).choose_spec.2)
    (fun i p=>by rw [(active i).choose_spec.1 p]) s dense
  let names:{c:A.Center // Proper A c}≃{v // keep v}:={
    toFun:=fun c=>⟨c.val.val,c.val.property,c.property⟩
    invFun:=fun i=>⟨center i,active i⟩
    left_inv:=fun _=>rfl
    right_inv:=fun _=>rfl}
  rwa [Nat.card_congr names]

noncomputable abbrev degree (c:A.Center):=Nat.card (Ports A.domain c.val)

noncomputable def sides:A.Old⊕A.Center≃Orbit a:=by
  classical
  let eq:A.Center≃{v:Orbit a // ¬A.side v=true}:=Equiv.subtypeEquivRight (fun _=>Bool.eq_false_iff)
  exact ((Equiv.refl _).sumCongr eq).trans (Equiv.sumCompl _)

/-- Count incidences in the bipartite quotient multigraph with loops
and multiple geometric edge representatives handled by the port types. -/
theorem center_degree_sum: (∑c:A.Center,degree A c)=Nat.card (EdgeClass a):=by
  classical
  let _:=finite_edge_classes A.edges
  let _:=finite_ends A.domain A.edges
  let f:CircleEnd A.domain A.side≃CenterPorts A:={
    toFun:=fun u=>⟨⟨u.val.1,u.property⟩,u.val.2⟩
    invFun:=fun u=>⟨⟨u.1.val,u.2⟩,u.1.property⟩
    left_inv:=fun _=>rfl
    right_inv:=fun _=>rfl}
  let both:OldEnd A.domain A.side⊕CircleEnd A.domain A.side≃AllPorts A.domain:=
    ((Equiv.refl _).sumCongr (Equiv.subtypeEquivRight (fun _=>Bool.eq_false_iff))).trans (Equiv.sumCompl _)
  have sum:=Nat.card_congr both
  have size:=Nat.card_congr (tags A.domain)
  have paired:=Nat.card_congr (crossing A.domain A.side A.alt)
  have centers:=Nat.card_congr f
  rw [Nat.card_sum] at sum
  rw [Nat.card_prod,show Nat.card Bool=2 by simp] at size
  rw [show Nat.card (CenterPorts A)=∑c:A.Center,degree A c from Nat.card_sigma] at centers
  omega

#print axioms proper_bound
#print axioms center_degree_sum
end WellNestedWordProblem.RelativeSurfaceMaps.LeafQuotients

import WellNestedWordProblem.RelativeSurfaceMaps.BipartiteBounds

namespace WellNestedWordProblem.RelativeSurfaceMaps.LeafQuotients
open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WNPlane WellNestedWordProblem.BassSerre WellNestedWordProblem.BassSerre.CyclicVertex WNPlane.FreeFactors
open WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree WellNestedWordProblem.SurfaceGraph.Polygon
attribute [local instance] WNPlane.projectInstance
variable {G V:Type} [Group G] {t:Rooted V} {a:Action G V t} (A:Atlas a)

private theorem tor_map {H K:Type} [Group H] [Group K] (f:H→*K) {x:H} (h:IsOfFinOrder x):IsOfFinOrder (f x):=by
  obtain ⟨k,hk,e⟩:=h.exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨k,hk,by rw [←map_pow,e,map_one]⟩

theorem live_generator (q:EdgeClass a):¬IsOfFinOrder (A.gen q:G):=by
  intro fin
  obtain ⟨n,hn,killed⟩:=fin.exists_pow_eq_one
  have tors:IsOfFinOrder (A.gen q):=isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,Subtype.ext killed⟩
  have no_port (c:A.Center) (p:Ports A.domain c.val):¬IsOfFinOrder (valueAtPort A.domain c.val A.gen p):=by
    intro h
    rw [A.power c p] at h
    have pw:IsOfFinOrder (A.root c ^ A.edgeIndex c p):=by
      cases b:A.sign c p <;> simpa [signed,b] using h
    rcases isOfFinOrder_pow.mp pw with root|zero
    · exact A.infinite c (tor_map (Fix a (A.domain.point c.val)).subtype root)
    · exact (A.positive c p).ne' zero
  let e:=representative A.domain q
  let l:=orbitOf a e.src
  let r:=orbitOf a e.dst
  let p:Ports A.domain l:=.inl ⟨q,rfl⟩
  let k:Ports A.domain r:=.inr ⟨q,rfl⟩
  cases side:A.side l with
  | false=>exact no_port ⟨l,side⟩ p (tor_map (leftRim A.domain e) tors)
  | true=>
    have other:A.side r=false:=(A.alt l p).trans (by rw [side];rfl)
    exact no_port ⟨r,other⟩ k (tor_map (rightRim A.domain e) tors)

theorem basis_at_center (c:A.Center) {X:Type} (b:Fix a (A.domain.point c.val)≃*FreeGroup X):Nonempty X:=by
  by_contra h
  let _ : IsEmpty X:=⟨fun x=>h ⟨x⟩⟩
  have eq:A.root c=1:=b.injective (Subsingleton.elim _ _)
  exact A.infinite c (by rw [eq];exact isOfFinOrder_iff_pow_eq_one.mpr ⟨1,by decide,by simp⟩)

/-- For rank r and m marks, the quotient of every such reduced
relative bipartite splitting has at most 5r+m-3 vertices and
6r+m-4 edges. All quantities are the actual geometric orbit counts. -/
theorem uniform_complexity {B:Type} [Fintype B] (ambient:FreeGroup B≃*G)
    (X:Orbit a→Type) [∀v,Fintype (X v)] [∀v,DecidableEq (X v)]
    (b:∀v,Fix a (A.domain.point v)≃*FreeGroup (X v))
    (noncyclic:∀v:A.Old,¬IsMulCommutative (Fix a (A.domain.point v.val)))
    {M:Type} [Finite M] (mark:M→A.Center) (nonempty:∀c:A.Center,Nonempty (Ports A.domain c.val))
    (reduced:∀c:A.Center,degree A c=1→Proper A c ∨ c∈Set.range mark):
    Nat.card (Orbit a)+3≤5*Nat.card B+Nat.card M ∧ Nat.card (EdgeClass a)+4≤6*Nat.card B+Nat.card M:=by
  classical
  let _ : Group.FG G:=Group.fg_of_surjective (f:=ambient.toMonoidHom) ambient.surjective
  let _:=A.finite_orbits
  let _:=finite_edge_classes A.edges
  let _:=Fintype.ofFinite (Orbit a)
  let _:=Fintype.ofFinite (EdgeClass a)
  have rank:Group.rank G=Nat.card B:=by
    have l:=Group.rank_le_of_surjective ambient.toMonoidHom ambient.surjective
    have r:=Group.rank_le_of_surjective ambient.symm.toMonoidHom ambient.symm.surjective
    rw [MarshallHall.rank_freeGroup_finite,←Nat.card_eq_fintype_card] at l r
    omega
  obtain ⟨S,num,gen⟩:=Group.rank_spec G
  have old:=old_bound A ambient X b noncyclic (fun c=>basis_at_center A c (b c.val)) (live_generator A)
  have center:=center_bound A S gen mark nonempty reduced
  have edges:=quotient_edge_bound A.domain A.no
  have split:=Nat.card_congr (sides A)
  rw [Nat.card_sum] at split
  omega

#print axioms uniform_complexity
end WellNestedWordProblem.RelativeSurfaceMaps.LeafQuotients

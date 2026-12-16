import WellNestedWordProblem.CubicalGeometry.IteratedLinks
namespace WellNestedWordProblem.CubicalGeometry.LinkProducts.ActionGraph
open WellNestedWordProblem.CubicalGeometry.LinkOrbit
variable {G:Type} [Group G] (A:ActionGraph G) (N:Subgroup G)

theorem orbit_eq {x y:A.V} : (⟦x⟧:Orbit N A.V)=⟦y⟧ ↔ Related N x y := by
  constructor
  · intro eq
    obtain ⟨g,h⟩:=MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact eq.symm))
    exact ⟨g.val,g.property,h⟩
  · rintro ⟨g,hg,eq⟩
    exact (Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨⟨g,hg⟩,eq⟩))).symm

theorem edge_iff {x y:A.V} : Edge N A.graph ⟦x⟧ ⟦y⟧ ↔ A.OrbitAdj N x y := by
  constructor
  · intro edge
    obtain ⟨z,eq,h⟩:=lift_edge A.graph (fun (k:N)=>A.move k.val) x _ edge
    obtain ⟨k,hk,rfl⟩:=(A.orbit_eq N).mp eq.symm
    exact ⟨k,hk,h⟩
  · rintro ⟨k,hk,h⟩
    exact ⟨x,k•y,rfl,(A.orbit_eq N).mpr ⟨k⁻¹,N.inv_mem hk,inv_smul_smul ..⟩,h⟩

private theorem small_lifts (S:Finset (Orbit N A.V)) (law:A.LiftClique N S.card)
    (clique:∀a∈S,∀b∈S,a≠b→Edge N A.graph a b) :
    ∃v:S→A.V,(∀i,(⟦v i⟧:Orbit N A.V)=i.val) ∧ ∀i j,i≠j→A.graph.Adj (v i) (v j) := by
  classical
  let e:S≃Fin S.card:=Fintype.equivFinOfCardEq (by simp)
  let p (i:Fin S.card):A.V:=(e.symm i).val.out
  have image (i:Fin S.card):(⟦p i⟧:Orbit N A.V)=(e.symm i).val:=Quotient.out_eq _
  obtain ⟨z,rep,adj⟩:=law p (by
    intro i j ne
    apply (A.edge_iff N).mp
    rw [image,image]
    exact clique _ (e.symm i).property _ (e.symm j).property (fun eq=>ne (e.symm.injective (Subtype.ext eq))))
  refine ⟨fun a=>z (e a),?_,fun i j ne=>adj _ _ (fun eq=>ne (e.injective eq))⟩
  intro i
  have eq:=((A.orbit_eq N).mpr (rep (e i))).symm.trans (image (e i))
  simpa using eq

/-- If all cliques up to one above the source bound lift, every
quotient clique has a simultaneous representative. No bound on clique
sizes in the quotient is assumed. The distinguished vertex is fixed. -/
theorem all_orbit_cliques (D:ℕ) (bound:∀k (v:Fin k→A.V),(∀i j,i≠j→A.graph.Adj (v i) (v j))→k≤D)
    (law:∀k,k≤D+1→A.LiftClique N k)
    (S:Finset (Orbit N A.V)) (x:A.V) (anchor:(⟦x⟧:Orbit N A.V)∈S)
    (clique:∀a∈S,∀b∈S,a≠b→Edge N A.graph a b):
    ∃v:S→A.V,(∀i,(⟦v i⟧:Orbit N A.V)=i.val ∧ Near A.graph x (v i)) ∧
      ∀i j,i≠j→A.graph.Adj (v i) (v j) := by
  classical
  have card:S.card≤D:=by
    by_contra! big
    obtain ⟨U,sub,size⟩:=Finset.exists_subset_card_eq (show D+1≤S.card by omega)
    obtain ⟨v,_,adj⟩:=A.small_lifts N U (law U.card (by omega)) (fun a ha b hb=>clique a (sub ha) b (sub hb))
    let e:Fin U.card≃U:=(Fintype.equivFinOfCardEq (by simp)).symm
    have tiny:=bound U.card (v∘e) (fun i j ne=>adj _ _ (fun eq=>ne (e.injective eq)))
    omega
  obtain ⟨z,hz,edge⟩:=A.small_lifts N S (law _ (by omega)) clique
  let o:S:=⟨⟦x⟧,anchor⟩
  obtain ⟨g,hg,moved⟩:=(A.orbit_eq N).mp (hz o)
  refine ⟨fun i=>g•z i,?_,fun i j ne=>A.move g (edge i j ne)⟩
  intro i
  refine ⟨((A.orbit_eq N).mpr (show Related N (g•z i) (z i) from ⟨g⁻¹,N.inv_mem hg,inv_smul_smul ..⟩)).trans (hz i),?_⟩
  by_cases eq:o=i
  · subst i; exact Or.inl moved.symm
  · exact Or.inr (moved ▸ A.move g (edge o i eq))

end WellNestedWordProblem.CubicalGeometry.LinkProducts.ActionGraph
#print axioms WellNestedWordProblem.CubicalGeometry.LinkProducts.ActionGraph.all_orbit_cliques

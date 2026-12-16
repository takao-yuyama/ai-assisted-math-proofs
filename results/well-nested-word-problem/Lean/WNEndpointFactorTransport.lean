import WNEndpointFreeProduct

/-! At a generic red point, compatible transports on the factors actually
used by the given blue words extend to one homomorphism. It transports
all subwords and all equal partial products simultaneously. -/
namespace WellNestedWordProblem.EndpointFreeProduct
open Monoid.CoprodI WellNestedWordProblem.EndpointArcs
variable {K I L : Type} {M : K→Type} [∀j,Group (M j)] [Group L]

theorem factor_transport (w : I→List ((j : K) × M j)) (f : I→(j : K)→M j→*L)
    (agree : ∀i l j,j∈(w i).map Sigma.fst → j∈(w l).map Sigma.fst → f i j=f l j) :
    ∃φ : Monoid.CoprodI M→*L,∀i s,s.Sublist (w i) →
      φ (spelling s)=(s.map (fun z => f i z.1 z.2)).prod := by
  classical
  let g (j : K) : M j→*L := if used : ∃i,j∈(w i).map Sigma.fst then f used.choose j else 1
  have eq (i : I) (j : K) (mem : j∈(w i).map Sigma.fst) : g j=f i j := by
    have witness : ∃z,j∈(w z).map Sigma.fst := ⟨i,mem⟩
    simp only [g,dif_pos witness]
    exact agree _ _ _ witness.choose_spec mem
  refine ⟨lift g,?_⟩
  intro i s sub
  rw [spelling,map_list_prod,List.map_map]
  apply congrArg List.prod; apply List.map_congr_left
  intro z hz
  change lift g (of z.2)=_
  rw [lift_of,eq i z.1 (List.mem_map.mpr ⟨z,sub.subset hz,rfl⟩)]

theorem shared_factors (s t : I→Monoid.CoprodI M) (w : I→List ((j : K) × M j))
    (path : ∀i,s i*spelling (w i)=t i) (x : Monoid.CoprodI M) {i l b}
    (hi : Touch s t direction x i b) (hl : Touch s t direction x l b) :
    ∃j,j∈(w i).map Sigma.fst ∧ j∈(w l).map Sigma.fst := by
  obtain ⟨j,eq,mem⟩ := touched_letter s t w path x hi
  obtain ⟨j',eq',mem'⟩ := touched_letter s t w path x hl
  obtain rfl := Option.some.inj (eq.symm.trans eq')
  exact ⟨_,mem,mem'⟩

#print axioms factor_transport
#print axioms shared_factors
end WellNestedWordProblem.EndpointFreeProduct

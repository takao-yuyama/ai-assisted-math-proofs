import WellNestedWordProblem.RelativeSurfaceMaps.TerminalCylinders
import WellNestedWordProblem.RelativeSurfaceMaps.TreeEuler

namespace WellNestedWordProblem.RelativeSurfaceMaps.LeafQuotients
open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WNPlane WellNestedWordProblem.BassSerre WellNestedWordProblem.BassSerre.CyclicVertex WNPlane.FreeFactors
open WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree
attribute [local instance] WNPlane.projectInstance
variable {G V:Type} [Group G] {t:Rooted V} {a:Action G V t} (A:Atlas a)

/-- Each noncyclic vertex consumes at least one unit of reduced rank.
Other vertex stabilizers have positive rank. -/
theorem old_bound {B:Type} [Fintype B] (ambient:FreeGroup B≃*G)
    (X:Orbit a→Type) [∀v,Fintype (X v)] [∀v,DecidableEq (X v)]
    (b:∀v,Fix a (A.domain.point v)≃*FreeGroup (X v)) (noncyclic:∀v:A.Old,¬IsMulCommutative (Fix a (A.domain.point v.val)))
    (center_live:∀v:A.Center,Nonempty (X v.val)) (live:∀q,¬IsOfFinOrder (A.gen q:G)):
    Nat.card A.Old+1≤Nat.card B:=by
  classical
  let _:=A.finite_orbits
  let _:=finite_edge_classes A.edges
  let _:=Fintype.ofFinite (Orbit a)
  let _:=Fintype.ofFinite (EdgeClass a)
  have eu:=RigidCopies.tree_euler A.domain ambient A.no b A.gen A.spans live
  let pair:=sides A
  let sizes (v:Orbit a):=Nat.card (X v)
  have sum:(∑v:Orbit a,sizes v)=(∑v:A.Old,sizes v.val)+(∑c:A.Center,sizes c.val):=by
    have eq: (∑i:A.Old⊕A.Center,sizes (pair i))=∑v:Orbit a,sizes v:=Fintype.sum_equiv pair _ _ (fun _=>rfl)
    rw [Fintype.sum_sum_type] at eq;exact eq.symm
  have lower (v:A.Old):2≤ sizes v.val:=by
    have _:=many_basis (b v.val) (noncyclic v)
    exact Nat.succ_le_of_lt (Finite.one_lt_card_iff_nontrivial.mpr inferInstance)
  have lower' (c:A.Center):1≤ sizes c.val:=Finite.card_pos_iff.mpr (center_live c)
  have old:2*Nat.card A.Old≤∑v:A.Old,sizes v.val:=by
    simpa [Nat.card_eq_fintype_card,mul_comm] using Finset.sum_le_sum (s:=Finset.univ) (fun v _=>lower v)
  have circ:Nat.card A.Center≤∑v:A.Center,sizes v.val:=by
    simpa [Nat.card_eq_fintype_card] using Finset.sum_le_sum (s:=Finset.univ) (fun v _=>lower' v)
  have count:=Nat.card_congr pair
  rw [Nat.card_sum] at count
  rw [show Nat.card ((v:Orbit a)×X v)=∑v:Orbit a,sizes v from Nat.card_sigma,sum] at eu
  omega

/-- Nonterminal cyclic vertices contribute at least two edge ends.
A terminal vertex of index one must carry a prescribed mark in a
reduced relative decomposition. -/
theorem center_bound [Group.FG G] (s:Finset G) (dense:Subgroup.closure (s:Set G)=⊤)
    {M:Type} [Finite M] (mark:M→A.Center)
    (nonempty:∀c:A.Center,Nonempty (Ports A.domain c.val))
    (reduced:∀c:A.Center,degree A c=1→Proper A c ∨ c∈Set.range mark):
    Nat.card A.Center+1≤Nat.card A.Old+Group.rank G+2*s.card+Nat.card M:=by
  classical
  let _:=A.finite_orbits
  let _:=finite_edge_classes A.edges
  let _:=Fintype.ofFinite (Orbit a)
  let _:=Fintype.ofFinite (EdgeClass a)
  let _:=Fintype.ofFinite M
  let proper:=Finset.univ.filter (Proper A)
  let marks:=Finset.univ.image mark
  have sz:proper.card=Nat.card {c:A.Center // Proper A c}:=by simp [proper,Nat.card_eq_fintype_card,Fintype.card_subtype]
  have mx:marks.card≤Nat.card M:=by simpa only [marks,Finset.card_univ,Nat.card_eq_fintype_card] using (Finset.card_image_le (s:=Finset.univ) (f:=mark))
  let g₁ (c:A.Center):=if c∈proper then 1 else 0
  let g₂ (c:A.Center):=if c∈marks then 1 else 0
  have local_bd (c:A.Center):2≤degree A c+g₁ c+g₂ c:=by
    let _:=nonempty c
    have pos:0<degree A c:=Nat.card_pos
    by_cases low:degree A c=1
    · rcases reduced c low with good|⟨m,hm⟩
      · have hit:c∈proper:=by simp [proper,good]
        simp only [g₁,hit,if_true,low];omega
      · have hit:c∈marks:=Finset.mem_image.mpr ⟨m,Finset.mem_univ _,hm⟩
        simp only [g₂,hit,if_true,low];omega
    · omega
  have sum:=Finset.sum_le_sum (s:=Finset.univ) (fun c _=>local_bd c)
  have ones (F:Finset A.Center):(∑c:A.Center,if c∈F then 1 else 0)=F.card:=by simp
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul,←Nat.card_eq_fintype_card,
    center_degree_sum,show (∑c:A.Center,g₁ c)=proper.card from ones proper,show (∑c:A.Center,g₂ c)=marks.card from ones marks] at sum
  have size:=Nat.card_congr (sides A)
  rw [Nat.card_sum] at size
  have edge:=quotient_edge_bound A.domain A.no
  have leaves:=proper_bound A s dense
  omega

#print axioms old_bound
#print axioms center_bound
end WellNestedWordProblem.RelativeSurfaceMaps.LeafQuotients

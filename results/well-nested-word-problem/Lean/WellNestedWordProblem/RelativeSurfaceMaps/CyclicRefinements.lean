import WellNestedWordProblem.RelativeSurfaceMaps.CyclicIndices

namespace WellNestedWordProblem.RelativeSurfaceMaps.CyclicCover
variable {G E I:Type} [Group G] [Fintype I] [DecidableEq E]

/-- One normal cover clears all cyclic incidence degrees at every
conjugate of every chosen cylinder. The subgroup used for the next
covering construction need not itself be normal. -/
theorem all_conjugates (u:G→*FreeGroup E) (injective:Function.Injective u)
    (a:I→G) (live:∀i,a i≠1) (degree:I→ℕ) (pos:∀i,0<degree i):
    ∃N:Subgroup G,N.Normal ∧ N.FiniteIndex ∧ ∀K≤N,∀i (g:G),
      K⊓Subgroup.zpowers (g*a i*g⁻¹)=K⊓Subgroup.zpowers (g*((a i)^(degree i))*g⁻¹):=by
  classical
  let d:=∏i,degree i
  let _ :NeZero d:=⟨(Finset.prod_pos (fun i _=>pos i)).ne'⟩
  obtain ⟨T,tFin,φ,orders⟩:=finite_permutation_cover (fun i=>u (a i)) (fun i h=>live i (injective (h.trans u.map_one.symm))) d
  let π:=φ.comp u
  refine ⟨π.ker,inferInstance,inferInstance,?_⟩
  intro K sub i g
  let ad:=MulAut.conj g
  have eq:orderOf (π (ad (a i)))=orderOf (π (a i)):=by
    change orderOf (π (g*a i*g⁻¹))=_
    rw [map_mul,map_mul,map_inv]
    exact (MulAut.conj (π g)).orderOf_eq _
  have n:degree i∣orderOf (π (ad (a i))):=eq.symm ▸ (Finset.dvd_prod_of_mem degree (Finset.mem_univ i)).trans (orders i)
  have one:=kernel_meets π (ad (a i)) (degree i) n
  have narrowed (B:Subgroup G):K⊓B=(B⊓π.ker)⊓K:=by rw [inf_assoc,inf_eq_right.mpr sub,inf_comm]
  change K⊓Subgroup.zpowers (ad (a i))=K⊓Subgroup.zpowers (ad ((a i)^(degree i)))
  rw [map_pow,narrowed,one,←narrowed]
#print axioms all_conjugates
end WellNestedWordProblem.RelativeSurfaceMaps.CyclicCover

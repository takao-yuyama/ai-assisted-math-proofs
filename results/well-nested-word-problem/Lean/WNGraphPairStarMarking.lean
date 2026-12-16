import WNGraphPairLineRows
namespace WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut
open Function WellNestedWordProblem.GraphPair.Whitehead.TreeRay
variable {I E B H U:Type} [Group H] [Fintype I] [Fintype E] [DecidableEq E] [Nontrivial E]
variable [DecidableEq B] [Finite B] [MulAction H U]

omit [Fintype I] [Fintype E] [DecidableEq E] [Nontrivial E] in
theorem represented_split {w v:Multiword I E} (rep:Represents w v) (split:HasFreeSplitting v):HasFreeSplitting w:=by
  obtain ⟨φ,row⟩:=rep
  obtain ⟨L,R,gl,gr,nl,nr,e,carry⟩:=split
  refine ⟨L,R,gl,gr,nl,nr,φ.trans e,fun i=>?_⟩
  obtain ⟨d,entry⟩:=row i
  obtain ⟨k,ok⟩:=carry i
  refine ⟨e d*k,?_⟩
  simpa [entry,mul_assoc] using ok

/-- Rechoose the representative in an incidence orbit by h⁻¹. Its
stabilizer is precisely the conjugated cyclic group, even when the
generator is a proper power. -/
theorem moving_stabilizer (o:U) (a h:H) (stab:MulAction.stabilizer H o=Subgroup.zpowers a):
    MulAction.stabilizer H (h⁻¹•o)=Subgroup.zpowers (h⁻¹*a*h):=by
  rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj,stab,MonoidHom.map_zpowers]
  simp

theorem change_act {K:Type} [Group K] (u:H≃*K) (o:U) (a:H)
    (stab:MulAction.stabilizer H o=Subgroup.zpowers a):
    let _:=MulAction.compHom U u.symm.toMonoidHom
    MulAction.stabilizer K o=Subgroup.zpowers (u a):=by
  dsimp only
  ext k
  change u.symm k∈MulAction.stabilizer H o ↔ _
  rw [stab,Subgroup.mem_zpowers_iff,Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨m,eq⟩
    exact ⟨m,by simpa using congrArg u eq⟩
  · rintro ⟨m,eq⟩
    exact ⟨m,by simpa using congrArg u.symm eq⟩

#print axioms represented_split
#print axioms change_act
end WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut

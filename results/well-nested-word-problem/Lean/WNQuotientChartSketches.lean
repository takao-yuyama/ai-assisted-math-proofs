import WNQuotientCompressedRules
import WNQuotientRegionPartition

/-! Every region of the same cut admits a bounded-label compressed
routing tree, and its symbolic component layout is recovered from the
tree and the ordered list of port names. -/
namespace WellNestedWordProblem.Quotient.ChartSketches
open WellNestedMCFG WellNestedWordProblem.Quotient.RegionInterfaces WellNestedWordProblem.Quotient.RegionTree WellNestedWordProblem.Quotient.RegionPartition
  WellNestedWordProblem.Quotient.CompressedRules WellNestedWordProblem.Quotient.Sketch WellNestedWordProblem.Quotient.LinearPorts WellNestedWordProblem.Quotient.Routing WellNestedWordProblem.Quotient.SlotTemplate
variable {T N : Type} {G : Grammar T N}

theorem partition (f : T→Nat) {M B a k : Nat} (pos : 0<M) (branch : 0<B) (wn : G.WellNested)
    (rank : ∀A,G.arity A≤k) (bounds : ∀p∈G.rules,p.body.length≤B ∧ MCFG.value f (terminals p.terms)≤a)
    {A : N} {w : Tuple T} (d : G.Derives A w) :
    ∃c : Cut G,c.top.root=A ∧ output c.top=w ∧ State f M (B*(M-1)+a) c ∧
      ∀p∈pieces (enclose c),Packed k B p := by
  let inv : Invariant G :=
    ⟨Packed k B,fun p hp kids names => WellNestedWordProblem.Quotient.CompressedRules.combined p hp kids names wn rank (bounds p hp).1,
      fun A ws hd => WellNestedWordProblem.Quotient.CompressedRules.port A ws hd (rank A) branch⟩
  exact partition_with inv f pos wn bounds d

def symbolic (arity : N→Nat) (ns : List N) : List (Tuple Variable) :=
  ns.zipIdx.map (fun p => (List.range (arity p.1)).map (fun j => [(p.2,j)]))

private theorem named (arity : N→Nat) (ns : List N) (v : Variable) (mem : v∈bodyVariables arity ns) :
    fetch (symbolic arity ns) v=[v] := by
  obtain ⟨pair,hp,hm⟩ := List.mem_flatMap.mp mem
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
  have where_ := List.mem_zipIdx' hp
  have hi : pair.2<ns.zipIdx.length := by simpa using where_.1
  have pick : ns.zipIdx[pair.2]=pair := by
    apply Prod.ext
    · rw [List.getElem_zipIdx]
      exact where_.2.symm
    · simp
  have node : (symbolic arity ns).getD pair.2 []=(List.range (arity pair.1)).map (fun j => [(pair.2,j)]) := by
    simp [symbolic,List.getD,List.getElem?_eq_getElem hi,pick]
  rw [fetch,node,←List.getElem_eq_getD (h:=by simpa using List.mem_range.mp hj)]
  simp

theorem recovered {p : Piece G} {z : Plan} (rep : Rep k B p z) (lin : Linear p) :
    evaluate (symbolic G.arity p.ports) z=shape p.terms := by
  rw [rep.output,run]
  trans (shape p.terms).map id
  · apply List.map_congr_left
    intro vs mem
    change vs.flatMap _=vs
    trans vs.flatMap (fun v => [v])
    · apply List.flatMap_congr
      intro v hv
      have all : v∈vars p.terms := by rw [←WellNestedWordProblem.Quotient.PeriodicTypes.shape_flat]; exact List.mem_flatten.mpr ⟨vs,mem,hv⟩
      exact named G.arity p.ports v (lin.mem_iff.mp all)
    · exact List.flatMap_singleton' vs
  · simp

#print axioms partition
#print axioms recovered
end WellNestedWordProblem.Quotient.ChartSketches

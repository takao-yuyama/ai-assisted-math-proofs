import WNMarkedDerivation
import ThreeTreeBias

/-! A finite bank of outside contexts for short pieces of accepted periodic
words. A bank key retains the ordered list of visible component indices. -/
namespace WellNestedWordProblem.Exchange.Torsion
open WellNestedWordProblem.WellNestedInsertion WellNestedWordProblem.ThreeTree.Grammar WellNestedWordProblem.MarkedDerivation
open WellNestedWordProblem.ThreeTree (nsum)
variable {T N : Type}

private theorem named {rs : List (Rule N T)} {xs : Tuple T} {q : Slot N T}
    (d : Raw rs q xs) (ts : List T) (full : ∀ t, t∈ts) :
    q ∈ (rs.map (fun r => Slot.name r.head)) ++ ts.map Slot.literal := by
  cases d with
  | literal t => exact List.mem_append_right _ (List.mem_map.mpr ⟨t,full t,rfl⟩)
  | prod p hp _ _ => exact List.mem_append_left _ (List.mem_map.mpr ⟨p,hp,rfl⟩)

/-- Any two selected subderivations with the same key use exactly the same
components in the fixed outside context, even if the ambient grammar deletes
unused components. The bank itself is independent of the input word. -/
theorem context_bank [Finite T] (rs : List (Rule N T)) (s : N) :
    ∃ bank : List (Context T), ∀ (w : List T) (o : Occurrence rs s w),
      ∃ c∈bank, holes c = holes o.outside ∧ Admits rs s c o.slot := by
  classical
  let _ : Fintype T := Fintype.ofFinite _
  let k := rankCap rs
  let names : List (Slot N T) := rs.map (fun r => Slot.name r.head) ++ Finset.univ.toList.map Slot.literal
  let profiles := names.flatMap (fun q => (listsUpTo (List.range k) k).map (fun seq => (q,seq)))
  let ok (p : Slot N T × List Nat) (c : Context T) := holes c = p.2 ∧ Admits rs s c p.1
  let pick (p : Slot N T × List Nat) : Context T := if h : ∃ c, ok p c then h.choose else []
  refine ⟨profiles.map pick,?_⟩
  intro w o
  let p := (o.slot,holes o.outside)
  have ready : ∃ c, ok p c := ⟨o.outside,rfl,o.replace⟩
  have entry : p ∈ profiles := by
    apply List.mem_flatMap.mpr
    refine ⟨o.slot,named o.derived _ (by simp),List.mem_map.mpr ⟨holes o.outside,?_,rfl⟩⟩
    exact listsUpTo_full _ _ _ (hole_bound _ o.unique o.bounded) (fun j hj => List.mem_range.mpr (o.bounded j hj))
  exact ⟨pick p,List.mem_map.mpr ⟨p,entry,rfl⟩,by simpa [pick,ready] using ready.choose_spec⟩

/-- For every sufficiently marked accepted word, one actual occurrence of
absolute mark weight between l+1 and a+b*l admits a fixed bank context. This
range is independent of how often a torsion word had to be repeated. -/
theorem short_fixed [Finite T] [Nonempty T] {L : WellNestedMCFG.Language T}
    (wn : WellNestedMCFG.IsWellNestedMCFL L) :
    ∃ (N : Type) (rs : List (Rule N (T×Bool))) (s : N) (bank : List (Context (T×Bool))),
      ∀ (w : List (T×Bool)) (l : Nat), w.map Prod.fst ∈ L →
      let f := fun a : T×Bool => if a.2 then 1 else 0
      l < nsum w f → ∃ (o : Occurrence rs s w) (c : Context (T×Bool)),
      c∈bank ∧ holes c = holes o.outside ∧ (plug c o.tuple).map Prod.fst ∈ L ∧
      l < markWeight f o.outside o.tuple ∧ markWeight f o.outside o.tuple ≤ rankCap rs+branchCap rs*l := by
  obtain ⟨N,rs,s,lang,trees⟩ := WellNestedWordProblem.MarkedDerivation.of_wellNested wn
  obtain ⟨bank,accessible⟩ := context_bank rs s
  refine ⟨N,rs,s,bank,?_⟩
  intro w l valid f score
  obtain ⟨t,total,atNode,_⟩ := trees w valid
  obtain ⟨u,below,low,up⟩ := WellNestedWordProblem.MarkedShorteningTree.first_crossing t l (total ▸ score)
  obtain ⟨o,hit⟩ := atNode u below
  obtain ⟨c,mem,same,use⟩ := accessible w o
  exact ⟨o,c,mem,same,(lang _).mp (use _ o.derived),hit ▸ low,hit ▸ up⟩

#print axioms short_fixed
end WellNestedWordProblem.Exchange.Torsion

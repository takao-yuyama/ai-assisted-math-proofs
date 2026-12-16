import WNQuotientChartPositionsNodes
import WNQuotientGridScale

/-! Good non-root occurrences are indexed by their actual, distinct
addresses. Their finite cardinal is the number in the density bound. -/
namespace WellNestedWordProblem.Quotient.GoodAddresses
open WellNestedMCFG WellNestedWordProblem.Quotient.ChartPositions WellNestedWordProblem.Quotient.RegionInterfaces WellNestedWordProblem.Quotient.RegionTree
  WellNestedWordProblem.Quotient.RegionPartition WellNestedWordProblem.Quotient.ManyRegions WellNestedWordProblem.Quotient.RegionWeights WellNestedWordProblem.Quotient.LinearPorts
  WellNestedWordProblem.Quotient.LiteralSlots
variable {N T:Type} {G:Grammar T N}

def pairs (c:Cut G) := (nodesList [] 0 c.children).filter (fun v=>decide (holes v.2≤2))

def addresses (c:Cut G) : Finset Address := ((pairs c).map Prod.fst).toFinset

theorem lower (c:Cut G) : (nodesList [] 0 c.children).map Prod.snd=forest c.children :=
  (List.cons.inj (ChartPositions.catalog [] (enclose c)).pieces_eq).2

theorem count (c:Cut G) : (addresses c).card=(good (forest c.children)).length := by
  have nodup : ((nodesList [] 0 c.children).map Prod.fst).Nodup :=
    (List.nodup_cons.mp (ChartPositions.catalog [] (enclose c)).unique).2
  have filt : ((pairs c).map Prod.fst).Nodup :=
    nodup.sublist (List.filter_sublist.map _)
  rw [addresses,List.toFinset_card_of_nodup filt,List.length_map,←lower]
  unfold good pairs
  rw [List.filter_map,List.length_map]
  rfl

theorem select {c:Cut G} (s:State f M U c) (q:Address) (mem:q∈addresses c) :
    ∃p:Piece G,(q,p)∈nodes [] (enclose c) ∧ holes p≤2 ∧ M≤weight f p ∧ weight f p≤U ∧ Linear p := by
  obtain ⟨⟨a,p⟩,hp,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
  simpa only [Prod.fst] using eq ▸ (show ∃r:Piece G,(a,r)∈nodes [] (enclose c) ∧ holes r≤2 ∧ M≤weight f r ∧ weight f r≤U ∧ Linear r from by
    obtain ⟨inside,two⟩ := List.mem_filter.mp hp
    have inforest : p∈forest c.children := lower c ▸ (List.mem_map_of_mem (f:=Prod.snd) inside)
    exact ⟨p,List.mem_cons_of_mem _ inside,of_decide_eq_true two,(s.below p inforest).1,(s.below p inforest).2,
      s.portLinearity _ (List.mem_cons_of_mem _ inforest)⟩)

theorem plenty {c:Cut G} (s:State f M U c) (full:MCFG.value f (output c.top).flatten=p*n)
    (positive:0<n) (mpos:0<M) (fits:M≤p) : n≤3*U*(addresses c).card := by
  rw [count]; exact WellNestedWordProblem.Quotient.GridScale.density s full positive mpos fits

#print axioms select
#print axioms plenty
end WellNestedWordProblem.Quotient.GoodAddresses

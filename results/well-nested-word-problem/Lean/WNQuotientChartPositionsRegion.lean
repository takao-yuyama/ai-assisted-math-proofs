import WNQuotientChartPositionsNodes

namespace WellNestedWordProblem.Quotient.ChartPositions
open WellNestedMCFG WellNestedWordProblem.Quotient.RegionInterfaces WellNestedWordProblem.Quotient.RegionTree WellNestedWordProblem.Quotient.LiteralSlots
open WellNestedWordProblem.Quotient.LinearPorts (Linear)
variable {N T:Type} {G:Grammar T N}

def owned (q:Address) (r:Run T) := decide (r.1=q)

private theorem filter_atoms (a q:Address) (p:Piece G) :
    (allRuns a p).filter (owned q)=if a=q then allRuns a p else [] := by
  simp only [allRuns,List.filter_map,owned,atom,Function.comp_def]
  split <;> rename_i h <;> simp [h]

private theorem lookup (q:Address) (p:Piece G) (v:List (Address×Piece G))
    (nd:(v.map Prod.fst).Nodup) (mem:(q,p)∈v) :
    (v.flatMap (fun x=>allRuns x.1 x.2)).filter (owned q)=allRuns q p := by
  have absent (vs:List (Address×Piece G)) (h:q∉vs.map Prod.fst) :
      (vs.flatMap (fun x=>allRuns x.1 x.2)).filter (owned q)=[] := by
    induction vs with
    | nil => rfl
    | cons x xs ih =>
      have ne : x.1≠q := fun eq=>h (by simp [eq])
      rw [List.flatMap_cons,List.filter_append,filter_atoms,if_neg ne,ih (fun m=>h (by simp [m]))]
      rfl
  induction v with
  | nil => cases mem
  | cons x xs ih =>
    have nd' := List.nodup_cons.mp nd
    rcases List.mem_cons.mp mem with eq|tail
    · subst x
      rw [List.flatMap_cons,List.filter_append,filter_atoms,if_pos rfl,absent xs nd'.1,List.append_nil]
    · have ne : x.1≠q := fun e=>nd'.1 (e ▸ List.mem_map_of_mem (f:=Prod.fst) tail)
      rw [List.flatMap_cons,List.filter_append,filter_atoms,if_neg ne,ih nd'.2 tail,List.nil_append]

theorem owned_slots (addr q:Address) (p:Piece G) (t:Tree G) (valid:Valid t) (lin:∀u∈pieces t,Linear u)
    (mem:(q,p)∈nodes addr t) :
    ((trace addr t).flatten.filter (owned q)).Perm (allRuns q p) := by
  have move := (permutation addr t valid lin).filter (owned q)
  rw [←(catalog addr t).inventory_eq,lookup q p _ (catalog addr t).unique mem] at move
  exact move

theorem payloads (addr:Address) (p:Piece G) : (allRuns addr p).map (fun r=>r.2.2)=slots p := by
  simpa only [allRuns,List.map_map,Function.comp_def,atom] using MCFG.map_getD_range (slots p) []

#print axioms owned_slots
end WellNestedWordProblem.Quotient.ChartPositions

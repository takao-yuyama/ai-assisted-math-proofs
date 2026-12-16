import WNQuotientChartPositionsRegion
import WNQuotientChartPositionsBits
import WNQuotientChartPositionsActual

namespace WellNestedWordProblem.Quotient.ChartPositions
open WellNestedMCFG WellNestedWordProblem.Quotient.RegionInterfaces WellNestedWordProblem.Quotient.RegionTree WellNestedWordProblem.Quotient.LiteralSlots WellNestedWordProblem.Quotient.TouchedRows
open WellNestedWordProblem.Quotient.LinearPorts (Linear)
variable {N T:Type} {G:Grammar T N}

def belongs (q:Address) (x:Tagged T) := decide (x.1.1=q)
def tape (addr:Address) (t:Tree G) := (trace addr t).flatten
def letters (addr:Address) (t:Tree G) := (paint addr t).flatten

def intervals (q:Address) (o:ℕ) : List (Run T)→Finset Span
  | [] => ∅
  | r::rs => let later := intervals q (o+r.2.2.length) rs
             if owned q r then insert ⟨o,o+r.2.2.length⟩ later else later

theorem letters_eq (addr:Address) (t:Tree G) : letters addr t=(tape addr t).flatMap expand := by
  unfold letters tape
  rw [←expanded]
  exact MCFG.Regroup.flatten_map_flatMap _ _

theorem spell (addr:Address) (t:Tree G) (valid:Valid t) : (letters addr t).map Prod.snd=(output (payload t)).flatten := by
  rw [←actual addr t valid]; simp [letters,cmap,List.map_flatten]

theorem same_mask (q a:Address) (j k:ℕ) (u:List T) :
    (stamp a j k u).map (belongs q)=List.replicate u.length (decide (a=q)) := by
  induction u generalizing k with
  | nil => rfl
  | cons x xs ih => exact congrArg (_::·) (ih _)

theorem cover (q:Address) (o:ℕ) (rs:List (Run T)) :
    (intervals q o rs).biUnion Span.sites=spots o ((rs.flatMap expand).map (belongs q)) := by
  induction rs generalizing o with
  | nil => simp [intervals,spots]
  | cons r rs ih =>
    rw [intervals]
    rw [List.flatMap_cons,List.map_append,spots_append,expand,same_mask,spots_const,List.length_replicate]
    cases h:decide (r.1=q) <;> simp [owned,h,ih,Span.sites]

theorem count_intervals (q:Address) (o:ℕ) (rs:List (Run T)) :
    (intervals q o rs).card≤(rs.filter (owned q)).length := by
  induction rs generalizing o with
  | nil => rfl
  | cons r rs ih =>
    cases h:owned q r with
    | false => simpa [intervals,h] using ih (o+r.2.2.length)
    | true =>
      simp only [intervals,h,ite_true,List.filter_cons_of_pos,List.length_cons]
      exact (Finset.card_insert_le ..).trans (Nat.add_le_add_right (ih _) 1)

private theorem stamp_weight (q a:Address) (j k:ℕ) (b:T→Bool) (u:List T) :
    MCFG.value (fun x => if belongs q x && b x.2 then 1 else 0) (stamp a j k u)=
      if a=q then MCFG.value (fun x=>if b x then 1 else 0) u else 0 := by
  induction u generalizing k with
  | nil => simp [stamp]
  | cons x u ih =>
    rw [stamp,MCFG.value_cons,ih]; by_cases e:a=q <;> simp [belongs,e,MCFG.value_cons]

private theorem tape_weight (q:Address) (b:T→Bool) (rs:List (Run T)) :
    MCFG.value (fun x => if belongs q x && b x.2 then 1 else 0) (rs.flatMap expand)=
      MCFG.value (fun r=>MCFG.value (fun x=>if b x then 1 else 0) r.2.2) (rs.filter (owned q)) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.flatMap_cons,MCFG.value_append,expand,stamp_weight,ih]
    by_cases e:r.1=q <;> simp [owned,e,MCFG.value_cons]

theorem region_mass (addr q:Address) (b:T→Bool) (p:Piece G) (t:Tree G) (valid:Valid t)
    (lin:∀u∈pieces t,Linear u) (mem:(q,p)∈nodes addr t) :
    (spots 0 ((letters addr t).map (belongs q)) ∩ spots 0 ((letters addr t).map (fun x=>b x.2))).card =
      WellNestedWordProblem.Quotient.RegionWeights.weight (fun x=>if b x then 1 else 0) p := by
  rw [spots_and,spots_card,letters_eq,tape_weight,←slots_weight, MCFG.value_flatten]
  have perm := owned_slots addr q p t valid lin mem
  have right := congrArg (fun list : List (List T) => (list.map (MCFG.value (fun x=>if b x then 1 else 0))).sum) (payloads q p)
  exact ((perm.map (fun r=>MCFG.value (fun x=>if b x then 1 else 0) r.2.2)).sum_eq).trans (by simpa only [List.map_map,Function.comp_def] using right)

#print axioms region_mass
#print axioms cover
end WellNestedWordProblem.Quotient.ChartPositions

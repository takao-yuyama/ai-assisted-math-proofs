import WNQuotientChartPositionsSpans
import WNQuotientPhysicalOverlay

namespace WellNestedWordProblem.Quotient.ChartPositions
open WellNestedMCFG WellNestedWordProblem.Quotient.RegionInterfaces WellNestedWordProblem.Quotient.RegionTree WellNestedWordProblem.Quotient.LiteralSlots
open WellNestedWordProblem.Quotient.LinearPorts (Linear)
variable {N T:Type} {G:Grammar T N}

def Clustered (w:List Bool) (k:ℕ) : Prop :=
  ∃pre:ℕ,∃spans:List (ℕ×ℕ×ℕ),spans.length≤k ∧
    w=List.replicate pre false++spans.flatMap (fun p => List.replicate p.2.1 true++List.replicate p.2.2 false)

private theorem prepend (w:List Bool) (n:ℕ) (b:Bool) {k:ℕ} (h:Clustered w k) :
    Clustered (List.replicate n b++w) (if b then k+1 else k) := by
  obtain ⟨pre,spans,le,eq⟩ := h
  cases b with
  | false => exact ⟨n+pre,spans,le,by rw [eq,List.replicate_add,List.append_assoc]⟩
  | true =>
    exact ⟨0,(0,n,pre)::spans,by simpa using le,by simp [eq,List.append_assoc]⟩

theorem clip (q:Address) (rs:List (Run T)) (l n:ℕ) :
    Clustered ((((rs.flatMap expand).map (belongs q)).drop l).take n) ((rs.filter (owned q)).length) := by
  induction rs generalizing l n with
  | nil => exact ⟨0,[],by simp,by simp⟩
  | cons r rs ih =>
    rw [List.flatMap_cons,List.map_append,expand,same_mask,List.drop_append,List.take_append]
    simp only [List.drop_replicate,List.take_replicate,List.length_replicate]
    have h := prepend _ (min n (r.2.2.length-l)) (owned q r) (ih (l-r.2.2.length) (n-(r.2.2.length-l)))
    have eq : ((r::rs).filter (owned q)).length=if owned q r then (rs.filter (owned q)).length+1 else (rs.filter (owned q)).length := by
      cases e:owned q r <;> simp [e]
    rw [eq]; exact h

theorem clustered (q:Address) (p:Piece G) (t:Tree G) (valid:Valid t) (lin:∀u∈pieces t,Linear u)
    (mem:(q,p)∈nodes [] t) (l n:ℕ) :
    Clustered (((WellNestedWordProblem.Quotient.PhysicalOverlay.mask t q).drop l).take n) (slots p).length := by
  have same := (owned_slots [] q p t valid lin mem).length_eq
  simp only [allRuns,List.length_map,List.length_range] at same
  change Clustered ((((letters [] t).map (belongs q)).drop l).take n) _
  rw [letters_eq,←same]
  exact clip .. 

#print axioms clustered
end WellNestedWordProblem.Quotient.ChartPositions

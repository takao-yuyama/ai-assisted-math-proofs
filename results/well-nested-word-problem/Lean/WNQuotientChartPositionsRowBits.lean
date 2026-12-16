import WNQuotientChartPositionsBits
import WNExchangeCells

namespace WellNestedWordProblem.Quotient.ChartPositions
open WellNestedMCFG WellNestedWordProblem.Quotient.TouchedRows
variable {T:Type}

theorem upper_spot (o:ℕ) (w:List Bool) (i:ℕ) (h:i∈spots o w) : i<o+w.length := by
  induction w generalizing o with
  | nil => cases h
  | cons b w ih =>
    cases b with
    | false => have a := ih (o+1) h; simp; omega
    | true =>
      rcases Finset.mem_insert.mp h with rfl|tail
      · simp
      · have a := ih (o+1) tail; simp; omega

theorem restriction (bits:List Bool) (s n:ℕ) :
    spots s ((bits.drop s).take n) = spots 0 bits ∩ (Span.mk s (s+n)).sites := by
  ext i
  by_cases lo:s≤i
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le lo
    by_cases hi:k<n
    · simp only [sites_get,Finset.mem_inter,Span.sites,Finset.mem_Ico]
      have eq := sites_get 0 bits (s+k)
      rw [Nat.zero_add] at eq
      rw [eq]
      simp [List.getD_eq_getElem?_getD,List.getElem?_take_of_lt hi,List.getElem?_drop,hi]
    · have out (h:s+k∈spots s ((bits.drop s).take n)) := upper_spot _ _ _ h
      simp [Span.sites,Finset.mem_Ico,hi]
      intro h
      have h' := out h
      simp at h'
      omega
  · have out : i∉spots s ((bits.drop s).take n) := fun h=>lo (lower_spot _ _ _ h)
    simp [out,Span.sites,Finset.mem_Ico,lo]

theorem masked_marks (bits:List Bool) (w:List T) (b:T→Bool) (o:ℕ) (eq:bits.length=w.length) :
    (spots o bits ∩ spots o (w.map b)).card =
      WellNestedWordProblem.ThreeTree.nsum (bits.zip w) (fun p=>if p.1 then (if b p.2 then 1 else 0) else 0) := by
  let z := bits.zip w
  have l : z.map Prod.fst=bits := List.map_fst_zip eq.le
  have r : z.map (fun p=>b p.2)=w.map b := by
    have h : z.map Prod.snd=w := List.map_snd_zip eq.ge
    simpa only [List.map_map,Function.comp_def] using congrArg (List.map b) h
  rw [←l,←r,spots_and,spots_card,l]
  change MCFG.value (fun a:Bool×T=>if a.1 && b a.2 then (1:ℕ) else 0) z=MCFG.value (fun a:Bool×T=>if a.1 then (if b a.2 then (1:ℕ) else 0) else 0) z
  congr 1
  funext x
  cases h:x.1 <;> simp [h]

theorem owner_disjoint (q r:Address) (ne:q≠r) (w:List (Tagged T)) :
    Disjoint (spots 0 (w.map (fun x=>decide (x.1.1=q)))) (spots 0 (w.map (fun x=>decide (x.1.1=r)))) := by
  apply Finset.disjoint_iff_inter_eq_empty.mpr
  rw [spots_and]
  have f : (fun x:Tagged T=>decide (x.1.1=q) && decide (x.1.1=r))=fun _=>false := by
    funext x; by_cases e:x.1.1=q <;> simp [e,ne]
  rw [f,List.map_const',spots_const]
  rfl

#print axioms restriction
#print axioms masked_marks
end WellNestedWordProblem.Quotient.ChartPositions

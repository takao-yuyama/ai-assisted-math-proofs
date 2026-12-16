import WNQuotientChartPositionsExchange

namespace WellNestedWordProblem.Quotient.ChartPositions
open WellNestedMCFG WellNestedWordProblem.Quotient.RegionInterfaces WellNestedWordProblem.Quotient.RegionTree WellNestedWordProblem.Quotient.LiteralSlots
open WellNestedWordProblem.Quotient.SlotTemplate (shape)
variable {N T A B C:Type} {G:Grammar T N}

theorem cmap_comp (f:A→B) (g:B→C) (a:Tuple A) : cmap g (cmap f a)=cmap (g∘f) a := by
  simp [cmap,List.map_map,Function.comp_def]

theorem actual (addr:Address) (t:Tree G) (good:Valid t) : cmap Prod.snd (paint addr t)=output (payload t) := by
  match t with
  | .node p cs =>
    cases good with | node _ _ _ values valid =>
      have descend (x) (mem:x∈cs) (i:ℕ) : cmap Prod.snd (paint (i::addr) x)=output (payload x) := actual _ _ (valid _ mem)
      have forest (fs:List (Tree G)) (sub:∀x∈fs,x∈cs) (i:ℕ) :
          (paintList addr i fs).map (cmap Prod.snd)=fs.map (fun x => output (payload x)) := by
        induction fs generalizing i with
        | nil => rfl
        | cons x fs ih => exact congrArg₂ List.cons (descend x (sub _ (by simp)) i) (ih (fun u hu=>sub _ (by simp [hu])) _)
      change cmap Prod.snd (assembleRows _ _ _ _) = output p
      rw [map_rows,forest cs (fun _ h => h),values]
      simp only [stamp_values]
      exact terminal_rows p p.fills
termination_by sizeOf t
decreasing_by have := List.sizeOf_lt_of_mem mem; simp_wf; omega

/-- A single physical record simultaneously spells both original yields.
The record specifies a literal region, slot and offset, and the two actual
letters. A choice of regions always produces another grammatical tuple. -/
theorem physical_exchange (addr:Address) (t d:Tree G) (same:Same t d) (vt:Valid t) (vd:Valid d) :
    ∃w:Tuple (Joint T),cmap (fun x => x.2.1) w=output (payload t) ∧ cmap (fun x => x.2.2) w=output (payload d) ∧
      cmap Prod.fst w=cmap Prod.fst (paint addr t) ∧ cmap Prod.fst w=cmap Prod.fst (paint addr d) ∧
      ∀pick:Address→Bool,G.Derives (payload t).root (cmap (decideCell pick) w) := by
  obtain ⟨w,l,r,der⟩ := exchange addr t d same vt vd
  refine ⟨w,?_,?_,?_,?_,der⟩
  · rw [←actual addr t vt,←l,cmap_comp]; rfl
  · rw [←actual addr d vd,←r,cmap_comp]; rfl
  · rw [←l,cmap_comp]; rfl
  · rw [←r,cmap_comp]; rfl

#print axioms physical_exchange
end WellNestedWordProblem.Quotient.ChartPositions

import WNQuotientChartPositionsActual
import WNExchangeWord

/-! Materialize the same ownership mask on all members of a chart
class. Replacing one address produces the ordinary Boolean overlay of
the two complete, ordered physical words. -/
namespace WellNestedWordProblem.Quotient.PhysicalOverlay
open WellNestedMCFG WellNestedWordProblem.Quotient.RegionInterfaces WellNestedWordProblem.Quotient.RegionTree WellNestedWordProblem.Quotient.ChartPositions
open WellNestedWordProblem.Exchange.Positions (overlay)
variable {N T : Type} {G : Grammar T N}

def mask (t:Tree G) (addr:Address) : List Bool :=
  (paint [] t).flatten.map (fun x=>decide (x.1.1=addr))

private theorem join_map {A B:Type} (f:A→B) (L:Tuple A) : (cmap f L).flatten=L.flatten.map f := by
  induction L with | nil => rfl | cons x xs ih => simpa [cmap,List.map_append] using congrArg (x.map f++·) ih

theorem shared {t d:Tree G} (same:Same t d) (vt:Valid t) (vd:Valid d) (addr:Address) :
    mask t addr=mask d addr := by
  obtain ⟨w,_,_,lt,rt,_⟩ := physical_exchange [] t d same vt vd
  have eq := congrArg List.flatten (lt.symm.trans rt)
  rw [join_map,join_map] at eq
  simpa [mask,List.map_map,Function.comp_def] using congrArg (List.map (fun x:Position=>decide (x.1=addr))) eq

private theorem mix (addr:Address) (w:List (Joint T)) :
    overlay (w.map (fun x=>decide (x.1.1=addr))) (w.map (fun x=>x.2.1)) (w.map (fun x=>x.2.2)) =
      w.map (decideCell (fun a=>decide (a=addr))) := by
  induction w with | nil => rfl | cons a as ih => exact congrArg (_::·) ih

theorem accepted {t d:Tree G} (same:Same t d) (vt:Valid t) (vd:Valid d) (head:(payload t).root=G.start)
    {x y:List T} (left:output (payload t)=[x]) (right:output (payload d)=[y]) (addr:Address) :
    (mask t addr).length=x.length ∧ overlay (mask t addr) x y∈G.language := by
  obtain ⟨w,l,r,place,_,der⟩ := physical_exchange [] t d same vt vd
  have left_ : w.flatten.map (fun x=>x.2.1)=x := by rw [←join_map,l,left]; simp
  have right_ : w.flatten.map (fun x=>x.2.2)=y := by rw [←join_map,r,right]; simp
  have m : w.flatten.map (fun x=>decide (x.1.1=addr))=mask t addr := by
    have eq := congrArg List.flatten place
    rw [join_map,join_map] at eq
    simpa [mask,List.map_map,Function.comp_def] using congrArg (List.map (fun x:Position=>decide (x.1=addr))) eq
  have acc := der (fun i=>decide (i=addr))
  rw [head] at acc
  have count : (cmap (decideCell (fun i=>decide (i=addr))) w).length=1 := acc.arity.trans G.start_arity
  have asOne {A:Type} (v:List (List A)) (h:v.length=1) : v=[v.flatten] := by
    cases v with | nil => simp at h | cons u us => cases us <;> simp_all
  rw [asOne _ count,join_map,←mix,m,left_,right_] at acc
  exact ⟨by rw [←m,←left_]; simp only [List.length_map],acc⟩

#print axioms accepted
end WellNestedWordProblem.Quotient.PhysicalOverlay

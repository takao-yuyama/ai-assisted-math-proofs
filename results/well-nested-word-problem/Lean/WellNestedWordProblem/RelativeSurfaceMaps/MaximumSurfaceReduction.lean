import WellNestedWordProblem.RelativeSurfaceMaps.OrigamiComponentReplacement
import WellNestedWordProblem.RelativeSurfaceMaps.FamilySubstitution

/-! Once local surface families are available, they can be combined
over the actual maximizing graph with the same degree at every port. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.Relative

open WellNestedWordProblem.SurfaceGraph.Seam
open scoped BigOperators

noncomputable section

variable {K I H : Type} [Fintype K] [Group H] {a : I → H}
variable {J B : K → Type} [∀ k, Fintype (J k)] [∀ k, Group (B k)] {rim : ∀ k, J k → B k}
variable (F : ∀ k, Hom a (rim k)) (S : ∀ k, Admissible (rim k))

private abbrev SurfaceFacesInComponent (k : K) := (v : (S k).V) × ((S k).piece v).J
private abbrev CopiesOfPieces := (k : K) × Fin (copies (fun k => (S k).sheets) k) × (S k).V

/-- Compose local surface families across maps with a balanced
total peripheral degree, retaining the same number of copies at every
mark of each local family. -/
def Admissible.poolComponents (n : ℕ) (pos : 0 < n)
    (degree : ∀ i, total (fun z : Σ k, J k => (F z.1).port z.2)
      (fun z => (F z.1).degree z.2) i = n) :
    Admissible a where
  V := CopiesOfPieces S
  piece q := ((S q.1).piece q.2.2).push (F q.1)
  sheets := n * ∏ k, (S k).sheets
  pos := Nat.mul_pos pos (Finset.prod_pos (fun k _ => (S k).pos))
  uniform i := by
    classical
    let s (k : K) := (S k).sheets
    let port (k : K) (z : SurfaceFacesInComponent S k) := ((S k).piece z.1).port z.2
    let weight (k : K) (z : SurfaceFacesInComponent S k) := ((S k).piece z.1).degree z.2
    let outerPort (z : Σ k, J k) := (F z.1).port z.2
    let outerDegree (z : Σ k, J k) := (F z.1).degree z.2
    let newPort := outerPort ∘ liftedPort port s
    let newDegree (q : Copies (Face := SurfaceFacesInComponent S) s) :=
      outerDegree (liftedPort port s q) * weight q.1 q.2.2
    let Q (v : CopiesOfPieces S) := ((S v.1).piece v.2.2).push (F v.1)
    let e : Copies (Face := SurfaceFacesInComponent S) s ≃ Σ v : CopiesOfPieces S, (Q v).J :=
      { toFun := fun ⟨k,c,v,j⟩ => ⟨⟨k,c,v⟩,((S k).piece v).identify (F k) j⟩
        invFun := fun ⟨⟨k,c,v⟩,j⟩ => ⟨k,c,v,(((S k).piece v).identify (F k)).symm j⟩
        left_inv := by rintro ⟨k,c,v,j⟩; dsimp; rw [Equiv.symm_apply_apply]
        right_inv := by rintro ⟨⟨k,c,v⟩,j⟩; dsimp; rw [Equiv.apply_symm_apply] }
    let a (q : Σ v : CopiesOfPieces S, (Q v).J) := (Q q.1).port q.2
    let d (q : Σ v : CopiesOfPieces S, (Q v).J) := (Q q.1).degree q.2
    let fibre := restrictEquiv e newPort a (fun ⟨k,c,v,j⟩ => ((S k).piece v).pushed_port (F k) j) i
    change total a d i = _
    calc
      _ = total newPort newDegree i := by
        rw [sum_over,sum_over]
        refine (Fintype.sum_equiv fibre _ _ (fun z => ?_)).symm
        rcases z with ⟨⟨k,c,v,j⟩,h⟩
        exact (((S k).piece v).pushed_degree (F k) j).symm
      _ = _ := (substitution_mass port weight s (fun k => (S k).uniform) outerPort outerDegree i).trans
        (congrArg (fun m => m * ∏ k, s k) (degree i))

end
end WellNestedWordProblem.RelativeSurfaceMaps.Relative

namespace WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.Competitor

open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning WellNestedWordProblem.SurfaceGraph.Seam
open WellNestedWordProblem.RelativeSurfaceMaps.Relative WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

variable {I E : Type} [Fintype I] [Finite E] [DecidableEq E] {w : Multiword I E}
variable (M : Competitor w) (positive : ∀ i, 0 < (w i).length)

private noncomputable abbrev basisAt (c : M.Components) :=
  (M.graph.componentMarking positive c).basisTarget (M.graph.componentTree c)

/-- At an actual maximum, a local improvement is impossible.
Local surfaces on the components then give an admissible family over
the original peripheral words. -/
theorem admissible_of_local_alternatives
    (maximal : ∀ N : Competitor w, (N.graph.eulerDefect : ℚ) / N.degree ≤
      (M.graph.eulerDefect : ℚ) / M.degree)
    (reduced : ∀ i, FreeGroup.IsCyclicallyReduced (w i))
    (live : ∀ i, ¬ IsOfFinOrder (FreeGroup.mk (w i)))
    (localAlternative : ∀ c : M.Components, Nonempty (Admissible (M.basisAt positive c)) ∨
      ∃ R : FreePairFamily (M.basisAt positive c),
        (R.sheets : ℤ) * (M.graph.connectedPart c).eulerDefect < R.defect) :
    Nonempty (Admissible (fun i => FreeGroup.mk (w i))) := by
  classical
  let _ := Fintype.ofFinite M.Components
  let _ (c : M.Components) := Fintype.ofFinite (M.Marks positive c)
  have each (c : M.Components) : Nonempty (Admissible (M.basisAt positive c)) := by
    rcases localAlternative c with surface | ⟨R,strict⟩
    · exact surface
    · exact (not_lt_of_ge (M.bound_component_replacement positive maximal reduced live R) strict).elim
  refine ⟨Admissible.poolComponents (M.componentTreeMap positive) (fun c => (each c).some) M.degree M.positive ?_⟩
  intro i
  simpa only [componentTreeMap_port,componentTreeMap_degree,componentFreeMap,Hom.onBasis]
    using M.componentMaps_degree positive i

end WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.Competitor

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.Relative.Admissible.poolComponents
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.BlockGluing.Competitor.admissible_of_local_alternatives

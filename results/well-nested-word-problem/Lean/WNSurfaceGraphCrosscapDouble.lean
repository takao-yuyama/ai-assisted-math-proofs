import WNSurfaceGraphCrosscapAlphabet
import WNSurfaceGraphCoverCollapse
namespace WellNestedWordProblem.SurfaceGraph.Crosscap
open WellNestedWordProblem.SurfaceGraph.Schreier WellNestedWordProblem.SurfaceGraph.Polygon

abbrev K (r b:ℕ) := (orientation (r+1) b).ker
abbrev Ends (b:ℕ) := Faces b×Side

/-- The canonical two-sheeted orientation cover of a compact standard
nonorientable surface. Its complete peripheral multiword is orientable
quadratic in an explicit finite free basis. -/
theorem orientation_double (r b:ℕ) :
    ∃(B:Type) (_:Finite B) (β:FreeGroup B≃*K r b) (W:Ends b→Word B),
      Function.Bijective (letterAt W) ∧ ∀z:Ends b,∃g:FreeGroup (Name (r+1) b),
        orientation (r+1) b g=z.2⁻¹ ∧ (β (value FreeGroup.of (W z))).val =
          g*signed (z.2==.front) (value FreeGroup.of (rims (r+1) b z.1))*g⁻¹ := by
  let π:=orientation (r+1) b
  obtain ⟨t,root⟩:=exists_tree π (onto r b)
  let W (z:Ends b):=collapse π t (half π z.2 (rims (r+1) b z.1))
  have paintedOnce : Function.Bijective (letterAt (fun j=>paint π 1 (rims (r+1) b j))) := by
    rw [show (fun j=>paint π 1 (rims (r+1) b j))=pattern (r+1) b from funext (painted (r+1) b)]
    exact all_once ..
  refine ⟨_,inferInstance,basis π t root,W,collapsed_bijective π t _ (half_once π _ paintedOnce),?_⟩
  intro z
  exact ⟨path π t z.2,path_image π t root _,half_read π t root _ (even _ _ _) _⟩

#print axioms orientation_double
end WellNestedWordProblem.SurfaceGraph.Crosscap

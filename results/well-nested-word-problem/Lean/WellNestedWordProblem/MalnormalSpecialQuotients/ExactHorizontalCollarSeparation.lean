import WellNestedWordProblem.MalnormalSpecialQuotients.HorizontalCutsFromPairedWalls

/-! If the selected horizontal cuts agree exactly with the
cooriented edge cuts, then proper separation by the latter
gives the uniform robust horizontal separation of the collar. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Development
noncomputable section

variable {L V I : Type} [Fintype L] {E : L→L→Prop} {X : Local E V} {o : V}
variable (C : I→Set (sites X o)) (active : (a : L)→I→Index E a→Prop)
variable {W : I→Type} (p : ∀ i,W i↪PhysicalWall E) (side : ∀ i,W i→sites X o→Bool)
variable (reads : ∀ i w (x y : sites X o),
  side i w x ≠ side i w y ↔ developedArtinSign (p i w) x ≠ developedArtinSign (p i w) y)
variable (chosen : ∀ i (w : W i),¬ active (p i w).1 i (p i w).2)

omit [Fintype L] in
include reads chosen in
theorem exact_edge_cut_count_le_horizontal (i : I) (x y : sites X o) :
    (physicalSeparators (side i) x y).ncard ≤
      ({w | ¬ active w.1 i w.2}∩physicalSeparators developedArtinSign x y).ncard := by
  have exactImage : p i '' physicalSeparators (side i) x y⊆
      {w | ¬ active w.1 i w.2}∩physicalSeparators developedArtinSign x y := by
    rintro _ ⟨w,look,rfl⟩
    exact ⟨chosen i w,(reads i w x y).mp look⟩
  have bound := Set.ncard_le_ncard exactImage
    ((finitely_many_native_artin_separators (E:=E) x.val y.val).subset Set.inter_subset_right)
  rw [Set.ncard_image_of_injective _ (p i).injective] at bound
  exact bound

include p reads chosen in
theorem uniform_horizontal_cuts_of_exact_edge_reads (κ : ℕ)
    (strong : ∀ B,∃ J,∀ i,∀ x∈C i,∀ y∈C i,J<(metric X o).d x y →
      B<(physicalSeparators (side i) x y).ncard) :
    ∃ J,UniformHorizontalCut C active κ J := by
  have enough (B : ℕ) : ∃ J,∀ i,∀ x∈C i,∀ y∈C i,J<(metric X o).d x y →
      B<({w | ¬ active w.1 i w.2}∩physicalSeparators developedArtinSign x y).ncard := by
    obtain ⟨J,detect⟩ := strong B
    exact ⟨J,fun i x hx y hy far=>(detect i x hx y hy far).trans_le
      (exact_edge_cut_count_le_horizontal active p side reads chosen i x y)⟩
  obtain ⟨J,robust⟩ := robust_developed_horizontal_cut_on C (fun i=>{w | ¬ active w.1 i w.2}) enough (2*κ)
  refine ⟨J,?_⟩
  intro i x hx y hy far
  obtain ⟨w,mem,avoidX,avoidY,stable⟩ := robust i x hx y hy far
  exact ⟨w,mem,avoidX,avoidY,fun x' y' nearX nearY=>stable x' y' (by omega) (by omega)⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.uniform_horizontal_cuts_of_exact_edge_reads

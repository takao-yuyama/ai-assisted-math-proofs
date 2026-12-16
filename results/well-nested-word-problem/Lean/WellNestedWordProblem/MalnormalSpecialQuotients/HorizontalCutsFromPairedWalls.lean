import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinRobustCollarCuts
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinFirstTurnCut

/-! Bounded disagreement with a common edge wall family
preserves proper separation in a collar. It therefore gives
the robust horizontal cuts used in the joined wall metric. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Development
noncomputable section

variable {L V I : Type} [Fintype L] {E : L → L → Prop}
variable {X : Local E V} {o : V}
variable (C : I → Set (sites X o)) (active : (a : L) → I → Index E a → Prop)
variable {W : I → Type} (physical : ∀ i, W i ↪ PhysicalWall E)
variable (intrinsic : ∀ i, W i → sites X o → Bool) (flips : ∀ i, W i → Bool)

def nativeReadWithCoorientation (i : I) (w : W i) (x : sites X o) : Bool :=
  Bool.xor (developedArtinSign (physical i w) x) (flips i w)

omit [Fintype L] in
theorem paired_wall_separators_le_horizontal (i : I) (x y : sites X o)
    (finiteX : {w | intrinsic i w x ≠ nativeReadWithCoorientation physical flips i w x}.Finite)
    (finiteY : {w | intrinsic i w y ≠ nativeReadWithCoorientation physical flips i w y}.Finite)
    (chosen : ∀ w : W i, ¬ active (physical i w).1 i (physical i w).2) :
    (physicalSeparators (intrinsic i) x y).ncard ≤
      ({w | ¬ active w.1 i w.2} ∩ physicalSeparators developedArtinSign x y).ncard +
      {w | intrinsic i w x ≠ nativeReadWithCoorientation physical flips i w x}.ncard +
      {w | intrinsic i w y ≠ nativeReadWithCoorientation physical flips i w y}.ncard := by
  let badX : Set (W i) := {w | intrinsic i w x ≠ nativeReadWithCoorientation physical flips i w x}
  let badY : Set (W i) := {w | intrinsic i w y ≠ nativeReadWithCoorientation physical flips i w y}
  let H : Set (PhysicalWall E) := {w | ¬ active w.1 i w.2} ∩ physicalSeparators developedArtinSign x y
  let cuts : Set (W i) := physical i ⁻¹' H
  have hf : H.Finite := (finitely_many_native_artin_separators x.val y.val).subset Set.inter_subset_right
  have cf : cuts.Finite := hf.preimage (physical i).injective.injOn
  have compare : physicalSeparators (intrinsic i) x y ⊆ (cuts ∪ badX) ∪ badY := by
    intro w diff
    by_cases dx : w∈badX
    · exact .inl (.inr dx)
    by_cases dy : w∈badY
    · exact .inr dy
    refine .inl (.inl ⟨chosen w,?_⟩)
    intro same
    change developedArtinSign (physical i w) x=developedArtinSign (physical i w) y at same
    have agreesX : intrinsic i w x = nativeReadWithCoorientation physical flips i w x := not_not.mp dx
    have agreesY : intrinsic i w y = nativeReadWithCoorientation physical flips i w y := not_not.mp dy
    apply diff
    rw [agreesX,agreesY,nativeReadWithCoorientation,nativeReadWithCoorientation,same]
  have compare' := Set.ncard_le_ncard compare ((cf.union finiteX).union finiteY)
  have union₁ := Set.ncard_union_le cuts badX
  have union₂ := Set.ncard_union_le (cuts ∪ badX) badY
  have all := Set.ncard_le_ncard (show physical i '' cuts ⊆ H from Set.image_preimage_subset _ _) hf
  rw [Set.ncard_image_of_injective _ (physical i).injective] at all
  change (physicalSeparators (intrinsic i) x y).ncard ≤ H.ncard + badX.ncard + badY.ncard
  omega

theorem uniform_horizontal_cuts_of_paired_walls
    (error κ : ℕ) (chosen : ∀ i (w : W i), ¬ active (physical i w).1 i (physical i w).2)
    (near : ∀ i, ∀ x ∈ C i, {w | intrinsic i w x ≠ nativeReadWithCoorientation physical flips i w x}.Finite ∧
      {w | intrinsic i w x ≠ nativeReadWithCoorientation physical flips i w x}.ncard ≤ error)
    (proper : ∀ B, ∃ J, ∀ i, ∀ x ∈ C i, ∀ y ∈ C i, J < (metric X o).d x y →
      B < (physicalSeparators (intrinsic i) x y).ncard) :
    ∃ J, UniformHorizontalCut C active κ J := by
  have enough (B : ℕ) : ∃ J, ∀ i, ∀ x ∈ C i, ∀ y ∈ C i, J < (metric X o).d x y →
      B < ({w | ¬ active w.1 i w.2} ∩ physicalSeparators developedArtinSign x y).ncard := by
    obtain ⟨J,low⟩ := proper (B+2*error)
    refine ⟨J,fun i x hx y hy far=>?_⟩
    obtain ⟨fx,nx⟩ := near i x hx
    obtain ⟨fy,ny⟩ := near i y hy
    have cmp := paired_wall_separators_le_horizontal active physical intrinsic flips i x y fx fy (chosen i)
    specialize low i x hx y hy far
    omega
  obtain ⟨J,robust⟩ := robust_developed_horizontal_cut_on C (fun i=>{w | ¬ active w.1 i w.2}) enough (2*κ)
  refine ⟨J,?_⟩
  intro i x hx y hy far
  obtain ⟨w,mem,avoidX,avoidY,stable⟩ := robust i x hx y hy far
  exact ⟨w,mem,avoidX,avoidY,fun x' y' closeX closeY=>stable x' y' (by omega) (by omega)⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.uniform_horizontal_cuts_of_paired_walls

import WellNestedWordProblem.CubicalGeometry.DescendingColors

/-! Descending wall types stabilize at their colour rank.
Consequently a gallery glued along higher colours preserves
the full boundary type, including the earlier cuts within it. -/
namespace WellNestedWordProblem.CubicalGeometry.WallColoring

variable {W : Type} (N : W→Finset W) {p : ℕ}

theorem same_stabilizes_at_color_rank (n : ℕ) (c d : W→Fin p) (w : W)
    (bound : (c w).val≤n) : Same N n c d w ↔ Same N (n+1) c d w := by
  induction n generalizing w with
  | zero =>
    constructor
    · intro agree
      have reads : c w=d w := agree
      refine ⟨reads,?_⟩
      intro v _ lower
      rcases lower with h|h
      · have small : (c v).val<(c w).val := h
        omega
      · rw [←reads] at h
        have small : (d v).val<(c w).val := h
        omega
    · exact Same.color N
  | succ n ih =>
    constructor <;> intro e
    all_goals
      obtain ⟨same,lower⟩ := e
      refine ⟨same,?_⟩
      intro v near hit
      have match_ := lower v near hit
      have vv := match_.color N
      have sl : c v<c w := by
        rcases hit with direct|other
        · exact direct
        · rwa [same,vv]
      have rank : (c v).val≤n := by
        have t : (c v).val<(c w).val := sl
        omega
    · exact (ih v rank).mp match_
    · exact (ih v rank).mpr match_

theorem same_type_passes_to_lower_color (k : ℕ) (c d : W→Fin (k+1)) (w v : W)
    (near : v∈N w) (lower : c v<c w) (agree : Same N k c d w) :
    Same N k c d v := by
  cases k with
  | zero =>
    have h : (c v).val<(c w).val := lower
    have cap := (c w).isLt
    omega
  | succ k =>
    have a := agree.2 v near (Or.inl lower)
    apply (same_stabilizes_at_color_rank N k c d v ?_).mp a
    have h : (c v).val<(c w).val := lower
    have cap := (c w).isLt
    omega

theorem higher_color_gallery_preserves_boundary_type
    (k n : ℕ) (paint : ℕ→W→Fin (k+1)) (gates : ℕ→W) (boundary : W) (j : Fin (k+1))
    (start : paint 0 boundary=j)
    (near : ∀ i<n,boundary∈N (gates i))
    (higher : ∀ i<n,j<paint i (gates i))
    (matched : ∀ i<n,Same N k (paint i) (paint (i+1)) (gates i)) :
    ∀ i≤n,Same N k (paint 0) (paint i) boundary := by
  intro i hi
  induction i with
  | zero => exact (same_equivalence N k boundary).refl _
  | succ i ih =>
    have prior := ih (by omega)
    have colour : paint i boundary=j := (prior.color N).symm.trans start
    have step := same_type_passes_to_lower_color N k (paint i) (paint (i+1)) (gates i) boundary
      (near i (by omega)) (colour ▸ higher i (by omega)) (matched i (by omega))
    exact (same_equivalence N k boundary).trans prior step

end WellNestedWordProblem.CubicalGeometry.WallColoring

#print axioms WellNestedWordProblem.CubicalGeometry.WallColoring.higher_color_gallery_preserves_boundary_type

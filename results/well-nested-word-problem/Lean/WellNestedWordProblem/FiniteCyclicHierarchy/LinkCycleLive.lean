import WellNestedWordProblem.FiniteCyclicHierarchy.ConeNormalize
import WellNestedWordProblem.FiniteCyclicHierarchy.FaceFollowing

/-! The faces of each simple cone, oriented around its center, form a
minimal successor-closed family. -/

namespace WellNestedWordProblem.FiniteCyclicHierarchy.Complex

open SimpleGraph WellNestedWordProblem.FiniteCyclicHierarchy.StablePairs
variable {V : Type} (X : Complex V)

theorem linkCycle_minimal {x u : V} {p : (X.link x).Walk u u} (cycle : p.IsCycle) :
    ∃ W : Finset X.OrderedFace, MinimalLive X.FollowsFace W ∧
      ∀ d : (X.link x).Dart, d ∈ p.darts → X.ordered d.adj ∈ W := by
  classical
  have three := cycle.isCircuit.three_le_length
  have pos : 0 < p.length := by omega
  let a (i : ℕ) := if h : i < p.length then X.coneAt p ⟨i, h⟩ else X.coneAt p ⟨0, pos⟩
  let W := (Finset.range p.length).image a
  have atLt (i : ℕ) (h : i < p.length) : a i = X.coneAt p ⟨i, h⟩ := dif_pos h
  have atEnd : a p.length = a 0 :=
    (dif_neg (show ¬ p.length < p.length by omega)).trans (atLt 0 pos).symm
  have start_unique {i j : ℕ} (hi : i < p.length) (hj : j < p.length)
      (eq : p.getVert i = p.getVert j) : i = j :=
    cycle.getVert_injOn' (by change i ≤ p.length - 1; omega)
      (by change j ≤ p.length - 1; omega) eq
  have start (i : ℕ) (hi : i < p.length) : (a i).val.2.1 = p.getVert i :=
    (congrArg (fun t : X.OrderedFace => t.val.2.1) (atLt i hi))
  have go : ∀ i, i < p.length → X.FollowsFace (a i) (a (i + 1)) := by
    intro i hi
    by_cases inner : i + 1 < p.length
    · rw [atLt i hi, atLt (i + 1) inner]
      refine ⟨rfl, rfl, fun eq => ?_⟩
      change p.getVert i = p.getVert (i + 2) at eq
      by_cases ii : i + 2 < p.length
      · have ij := start_unique hi ii eq
        omega
      · have endEq : i + 2 = p.length := by omega
        have atStart : p.getVert i = p.getVert 0 :=
          eq.trans (by rw [endEq, Walk.getVert_length, Walk.getVert_zero])
        have i0 := start_unique hi pos atStart
        omega
    · have endEq : i + 1 = p.length := by omega
      rw [atLt i hi, endEq, atEnd, atLt 0 pos]
      refine ⟨rfl, ?_, fun eq => ?_⟩
      · change p.getVert (i + 1) = p.getVert 0
        rw [endEq, Walk.getVert_length, Walk.getVert_zero]
      · change p.getVert i = p.getVert 1 at eq
        have i1 := start_unique hi (by omega) eq
        omega
  refine ⟨W, minimalLive_of_cycle (fun t => t.val.2.1) (fun t => t.val.2.2) a _ pos atEnd
    (fun i hi j hj eq => start_unique hi hj ((start i hi).symm.trans (eq.trans (start j hj))))
    go (fun _ _ _ _ step => step.2.1), ?_⟩
  intro d hd
  obtain ⟨i, il, hit⟩ := List.mem_iff_getElem.mp hd
  have bound : i < p.length := by simpa only [Walk.length_darts] using il
  have h := (Walk.darts_getElem_eq_getVert i il).symm.trans hit
  have same : a i = X.ordered d.adj := (atLt i bound).trans (Subtype.ext (Prod.ext rfl
    (Prod.ext (congrArg (fun t : (X.link x).Dart => t.fst) h)
      (congrArg (fun t : (X.link x).Dart => t.snd) h))))
  exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr bound, same⟩

theorem fan_faces_in_minimal {x b y z : V} (f : X.face x b y) (g : X.face x b z)
    (reach : (X.linkAway x b).Reachable y z) (different : y ≠ z) :
    ∃ W : Finset X.OrderedFace, MinimalLive X.FollowsFace W ∧
      X.ordered f ∈ W ∧ X.swapLastFace (X.ordered g) ∈ W := by
  obtain ⟨_, _, cycle, hf, hg, _⟩ := X.fan_cycle f g reach different
  obtain ⟨W, minimal, inside⟩ := X.linkCycle_minimal cycle
  exact ⟨W, minimal, inside _ hf, inside _ hg⟩

end WellNestedWordProblem.FiniteCyclicHierarchy.Complex

#print axioms WellNestedWordProblem.FiniteCyclicHierarchy.Complex.fan_faces_in_minimal

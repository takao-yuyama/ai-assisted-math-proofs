import WellNestedWordProblem.MalnormalSpecialQuotients.ExactSubfamilyOrbitIntersections

/-! Exact intersections in the tail and exact intersections
along the first carrier give exact intersections of the whole
family. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

open WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
noncomputable section

variable {G W I J : Type} [Group G] [MulAction G W]

theorem ExactOrbitIntersectionsAlong.reindex
    {K : Subgroup G} {C : Set W} {B : I→Set W}
    (h : ExactOrbitIntersectionsAlong K C B) (f : J→I) :
    ExactOrbitIntersectionsAlong K C (B ∘ f) := by
  let _ := MulAction.compHom W K.subtype
  let z := vertex (V := W) K
  intro S
  change z '' C∩carrierIntersection ((fun i => z '' B i) ∘ f) S=
    z '' (C∩carrierIntersection (B ∘ f) S)
  rw [carrier_intersection_of_reindexed_family,carrier_intersection_of_reindexed_family]
  exact h (f '' S)

theorem carrier_intersection_of_pair (B : I→Set W) (i j : I) :
    carrierIntersection B {i,j}=B i∩B j := by
  ext x
  constructor
  · intro h
    exact ⟨Set.mem_iInter.mp h ⟨i,Set.mem_insert _ _⟩,
      Set.mem_iInter.mp h ⟨j,Set.mem_insert_of_mem _ rfl⟩⟩
  · rintro ⟨hi,hj⟩
    apply Set.mem_iInter.mpr
    intro k
    rcases Set.mem_insert_iff.mp k.property with ki|kj
    · rw [ki]
      exact hi
    · rw [show k.val=j from kj]
      exact hj

theorem ExactOrbitIntersectionsAlong.through_pair
    {K : Subgroup G} {C : Set W} {B : I→Set W}
    (h : ExactOrbitIntersectionsAlong K C B) (i j : I) :
    letI := MulAction.compHom W K.subtype
    let z := vertex (V := W) K
    z '' C∩(z '' B i∩z '' B j)=z '' (C∩(B i∩B j)) := by
  let _ := MulAction.compHom W K.subtype
  let z := vertex (V := W) K
  have exact_ := h {i,j}
  change z '' C∩carrierIntersection (fun x => z '' B x) {i,j}=
    z '' (C∩carrierIntersection B {i,j}) at exact_
  rwa [carrier_intersection_of_pair,carrier_intersection_of_pair] at exact_

theorem ExactOrbitIntersectionsAlong.through_one
    {K : Subgroup G} {C : Set W} {B : I→Set W}
    (h : ExactOrbitIntersectionsAlong K C B) (i : I) :
    letI := MulAction.compHom W K.subtype
    let z := vertex (V := W) K
    z '' C∩z '' B i=z '' (C∩B i) := by
  have same := h.through_pair i i
  simpa only [Set.inter_self] using same

theorem exact_along_from_exact_head_pairs {K : Subgroup G} (C : Set W) (B : I→Set W)
    (bank : ExactOrbitIntersections K (fun i => C∩B i))
    (pairwise : letI := MulAction.compHom W K.subtype
      let z := vertex (V := W) K
      ∀ i, z '' C∩z '' B i=z '' (C∩B i)) :
    ExactOrbitIntersectionsAlong K C B := by
  let _ := MulAction.compHom W K.subtype
  let z := vertex (V := W) K
  intro S
  change z '' C∩carrierIntersection (fun i => z '' B i) S=z '' (C∩carrierIntersection B S)
  by_cases live : S.Nonempty
  · obtain ⟨i,hi⟩ := live
    have lhs : z '' C∩carrierIntersection (fun i => z '' B i) S=
        carrierIntersection (fun i => z '' (C∩B i)) S := by
      ext x
      constructor
      · rintro ⟨hC,hFam⟩
        apply Set.mem_iInter.mpr
        intro j
        change x∈z '' (C∩B j.val)
        rw [←pairwise j.val]
        exact ⟨hC,Set.mem_iInter.mp hFam j⟩
      · intro found
        have meets (j : S) : x∈z '' C∩z '' B j.val := by
          rw [pairwise j.val]
          exact Set.mem_iInter.mp found j
        exact ⟨(meets ⟨i,hi⟩).1,Set.mem_iInter.mpr (fun j => (meets j).2)⟩
    have rhs : C∩carrierIntersection B S=carrierIntersection (fun i => C∩B i) S := by
      ext x
      constructor
      · rintro ⟨hC,hFam⟩
        exact Set.mem_iInter.mpr (fun j => ⟨hC,Set.mem_iInter.mp hFam j⟩)
      · intro found
        have meets (j : S) : x∈C∩B j.val := Set.mem_iInter.mp found j
        exact ⟨(meets ⟨i,hi⟩).1,Set.mem_iInter.mpr (fun j => (meets j).2)⟩
    rw [lhs,rhs]
    exact bank S
  · have empty₁ : carrierIntersection (fun i => z '' B i) S=Set.univ := by
      apply Set.eq_univ_of_forall
      intro x
      exact Set.mem_iInter.mpr (fun j => (live ⟨j.val,j.property⟩).elim)
    have empty₂ : carrierIntersection B S=Set.univ := by
      apply Set.eq_univ_of_forall
      intro x
      exact Set.mem_iInter.mpr (fun j => (live ⟨j.val,j.property⟩).elim)
    rw [empty₁,empty₂,Set.inter_univ,Set.inter_univ]

theorem fin_carrier_intersection_with_head {n : ℕ}
    (B : Fin (n+1)→Set W) (J : Set (Fin (n+1))) (here : 0∈J) :
    carrierIntersection B J=B 0∩carrierIntersection (B ∘ Fin.succ) (Fin.succ ⁻¹' J) := by
  ext x
  constructor
  · intro h
    exact ⟨Set.mem_iInter.mp h ⟨0,here⟩,Set.mem_iInter.mpr (fun i =>
      Set.mem_iInter.mp h ⟨i.val.succ,i.property⟩)⟩
  · rintro ⟨head,tail⟩
    apply Set.mem_iInter.mpr
    rintro ⟨i,hi⟩
    refine Fin.cases (motive := fun k => k∈J → x∈B k) (fun _ => head) ?_ i hi
    exact fun j hj => Set.mem_iInter.mp tail ⟨j,hj⟩

theorem fin_carrier_intersection_without_head {n : ℕ}
    (B : Fin (n+1)→Set W) (J : Set (Fin (n+1))) (away : 0∉J) :
    carrierIntersection B J=carrierIntersection (B ∘ Fin.succ) (Fin.succ ⁻¹' J) := by
  ext x
  constructor
  · intro h
    exact Set.mem_iInter.mpr (fun i => Set.mem_iInter.mp h ⟨i.val.succ,i.property⟩)
  · intro h
    apply Set.mem_iInter.mpr
    rintro ⟨i,hi⟩
    refine Fin.cases (motive := fun k => k∈J → x∈B k) (fun at_ => (away at_).elim) ?_ i hi
    exact fun j hj => Set.mem_iInter.mp h ⟨j,hj⟩

theorem exact_fin_family_of_head_and_tail {n : ℕ} {K : Subgroup G} (B : Fin (n+1)→Set W)
    (tail : ExactOrbitIntersections K (B ∘ Fin.succ))
    (head : ExactOrbitIntersectionsAlong K (B 0) (B ∘ Fin.succ)) : ExactOrbitIntersections K B := by
  let _ := MulAction.compHom W K.subtype
  let z := vertex (V := W) K
  intro J
  change carrierIntersection (fun i => z '' B i) J=z '' carrierIntersection B J
  by_cases here : 0∈J
  · rw [fin_carrier_intersection_with_head _ J here,fin_carrier_intersection_with_head _ J here]
    exact head _
  · rw [fin_carrier_intersection_without_head _ J here,fin_carrier_intersection_without_head _ J here]
    exact tail _

end
end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.exact_along_from_exact_head_pairs
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.exact_fin_family_of_head_and_tail

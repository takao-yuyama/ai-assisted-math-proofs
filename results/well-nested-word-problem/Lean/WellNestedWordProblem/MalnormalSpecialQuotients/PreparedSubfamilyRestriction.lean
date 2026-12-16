import WellNestedWordProblem.MalnormalSpecialQuotients.PreparedSubfamilyIntersections

/-! The prepared short-move and contact hypotheses are inherited
by a tail family and by its based intersections with the first
carrier. They also persist through any further cover. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex
open scoped Pointwise
noncomputable section

variable {G W I : Type} [Group G] [MulAction G W] {D : Distance W}

theorem carrier_intersection_of_reindexed_family {J : Type} (f : J→I)
    (B : I→Set W) (S : Set J) :
    carrierIntersection (B ∘ f) S=carrierIntersection B (f '' S) := by
  ext x
  constructor
  · intro found
    apply Set.mem_iInter.mpr
    rintro ⟨_,i,hi,rfl⟩
    exact Set.mem_iInter.mp found ⟨i,hi⟩
  · intro found
    exact Set.mem_iInter.mpr (fun i => Set.mem_iInter.mp found ⟨f i.val,Set.mem_image_of_mem f i.property⟩)

theorem carrier_intersection_of_added_head {J : Type} (f : J→I)
    (B : I→Set W) (i : I) (S : Set J) (active : S.Nonempty) :
    carrierIntersection (fun j => B i∩B (f j)) S=carrierIntersection B (insert i (f '' S)) := by
  obtain ⟨j,hj⟩ := active
  ext x
  constructor
  · intro found
    apply Set.mem_iInter.mpr
    intro k
    rcases Set.mem_insert_iff.mp k.property with same|other
    · rw [same]
      exact (Set.mem_iInter.mp found ⟨j,hj⟩).1
    · obtain ⟨l,hl,read⟩ := other
      rw [←read]
      exact (Set.mem_iInter.mp found ⟨l,hl⟩).2
  · intro found
    apply Set.mem_iInter.mpr
    intro k
    exact ⟨Set.mem_iInter.mp found ⟨i,Set.mem_insert _ _⟩,
      Set.mem_iInter.mp found ⟨f k.val,Set.mem_insert_of_mem _ (Set.mem_image_of_mem f k.property)⟩⟩

theorem PreparedSubfamilies.refine {B : I→Set W} {N K : Subgroup G} {R S : ℕ}
    (h : PreparedSubfamilies D B N R S) (below : K≤N) :
    PreparedSubfamilies D B K R S := by
  exact ⟨fun j hj g hg => h.short j hj g (below hg),
    fun j k hj hk g hg => h.contact j k hj hk g (below hg)⟩

theorem PreparedSubfamilies.reindex {J : Type} {B : I→Set W} {N : Subgroup G} {R S : ℕ}
    (h : PreparedSubfamilies D B N R S) (f : J→I) :
    PreparedSubfamilies D (B ∘ f) N R S := by
  refine ⟨?_,?_⟩
  · intro j live g hg
    rw [carrier_intersection_of_reindexed_family]
    exact h.short (f '' j) (live.image f) g hg
  · intro j k liveJ liveK g hg
    rw [carrier_intersection_of_reindexed_family,carrier_intersection_of_reindexed_family]
    exact h.contact (f '' j) (f '' k) (liveJ.image f) (liveK.image f) g hg

theorem PreparedSubfamilies.intersect_with_head {J : Type} {B : I→Set W} {N : Subgroup G} {R S : ℕ}
    (h : PreparedSubfamilies D B N R S) (i : I) (f : J→I) :
    PreparedSubfamilies D (fun j => B i∩B (f j)) N R S := by
  refine ⟨?_,?_⟩
  · intro j live g hg
    rw [carrier_intersection_of_added_head f B i j live]
    exact h.short _ ⟨i,Set.mem_insert _ _⟩ g hg
  · intro j k liveJ liveK g hg
    rw [carrier_intersection_of_added_head f B i j liveJ,
      carrier_intersection_of_added_head f B i k liveK]
    exact h.contact _ _ ⟨i,Set.mem_insert _ _⟩ ⟨i,Set.mem_insert _ _⟩ g hg

end
end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.PreparedSubfamilies.intersect_with_head

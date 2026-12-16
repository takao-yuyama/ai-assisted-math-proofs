import WellNestedWordProblem.FiniteCyclicHierarchy.StableLive

/-! Invariant statements about finite families of successive faces can
be read through an injective change of labels. -/

namespace WellNestedWordProblem.FiniteCyclicHierarchy.StablePairs

variable {A B : Type} {R T : A → A → Prop} {S U : B → B → Prop}
variable {W : Finset A} (f : A ↪ B)

theorem live_map_iff (rel : ∀ x ∈ W, ∀ y ∈ W, S (f x) (f y) ↔ R x y) :
    Live S (W.map f) ↔ Live R W := by
  constructor
  · intro ⟨nonempty, next⟩
    refine ⟨Finset.map_nonempty.mp nonempty, fun x hx => ?_⟩
    obtain ⟨_, mem, step⟩ := next (f x) (Finset.mem_map_of_mem f hx)
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp mem
    exact ⟨y, hy, (rel x hx y hy).mp step⟩
  · intro ⟨nonempty, next⟩
    refine ⟨nonempty.map, fun x hx => ?_⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b, hb, step⟩ := next a ha
    exact ⟨f b, Finset.mem_map_of_mem f hb, (rel a ha b hb).mpr step⟩

theorem minimalLive_map_iff (rel : ∀ x ∈ W, ∀ y ∈ W, S (f x) (f y) ↔ R x y) :
    MinimalLive S (W.map f) ↔ MinimalLive R W := by
  classical
  constructor
  · intro h
    refine ⟨(live_map_iff f rel).mp h.live, fun V sub live => ?_⟩
    have mapped : Live S (V.map f) :=
      (live_map_iff f (fun x hx y hy => rel x (sub hx) y (sub hy))).mpr live
    exact (Finset.map_injective f) (h.minimal _ (Finset.map_subset_map.mpr sub) mapped)
  · intro h
    refine ⟨(live_map_iff f rel).mpr h.live, fun V sub live => ?_⟩
    let copy := W.filter (fun x => f x ∈ V)
    have image : copy.map f = V := by
      ext b
      refine ⟨fun hb => ?_, fun hb => ?_⟩
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hb
        exact (Finset.mem_filter.mp ha).2
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp (sub hb)
        exact Finset.mem_map_of_mem f (Finset.mem_filter.mpr ⟨ha, hb⟩)
    have copySub : copy ⊆ W := Finset.filter_subset ..
    have copyLive := (live_map_iff f (fun x hx y hy => rel x (copySub hx) y (copySub hy))).mp
      (image.symm ▸ live)
    rw [← image, h.minimal copy copySub copyLive]

theorem advances_via_equiv (e : A ≃ B)
    (before : ∀ x y, S (e x) (e y) ↔ R x y) (after : ∀ x y, U (e x) (e y) ↔ T x y)
    (advance : Advances S U) : Advances R T := by
  classical
  intro W h
  have mapped := (minimalLive_map_iff e.toEmbedding (fun x _ y _ => before x y)).mpr h
  obtain ⟨V, sub, live, keep⟩ := advance _ mapped
  let copy := W.filter (fun x => e x ∈ V)
  have image : copy.map e.toEmbedding = V := by
    ext y
    refine ⟨fun hy => ?_, fun hy => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
      exact (Finset.mem_filter.mp hx).2
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp (sub hy)
      exact Finset.mem_map_of_mem _ (Finset.mem_filter.mpr ⟨hx, hy⟩)
  have copyLive := (live_map_iff e.toEmbedding (fun x _ y _ => after x y)).mp (image.symm ▸ live)
  refine ⟨copy, Finset.filter_subset .., copyLive, fun eq x hx y hy step => ?_⟩
  have VEq : V = W.map e.toEmbedding := image.symm.trans (congrArg (Finset.map e.toEmbedding) eq)
  exact (after x y).mp (keep VEq (e x) (Finset.mem_map_of_mem _ hx) (e y)
    (Finset.mem_map_of_mem _ hy) ((before x y).mpr step))

theorem exists_preimage_finset (V : Finset B) (inside : ∀ y ∈ V, ∃ x, f x = y) :
    ∃ W : Finset A, W.map f = V := by
  classical
  induction V using Finset.induction with
  | empty => exact ⟨∅, Finset.map_empty _⟩
  | @insert y V hy ih =>
    obtain ⟨x, rfl⟩ := inside y (Finset.mem_insert_self _ _)
    obtain ⟨W, eq⟩ := ih (fun z hz => inside z (Finset.mem_insert_of_mem hz))
    exact ⟨insert x W, by rw [Finset.map_insert, eq]⟩

end WellNestedWordProblem.FiniteCyclicHierarchy.StablePairs

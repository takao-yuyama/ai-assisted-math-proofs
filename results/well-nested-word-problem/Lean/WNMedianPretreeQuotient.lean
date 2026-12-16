import WNMedianPretree

/-! Quotienting a median pretree by a relation with convex classes preserves
the pretree. The next finite-interval relation is defined by its actual
quotient intervals. -/
namespace WellNestedWordProblem.Pretree.MedianPretree

open Set

variable {V : Type*} (T : MedianPretree V) (R : Setoid V)

def Full : Prop :=
  ∀ ⦃a b c : V⦄, R.r a b → c ∈ T.interval a b → R.r a c

private theorem image_subset_representatives (full : T.Full R)
    {a b a' b' : V} (ha : R.r a a') (hb : R.r b b') :
    Quotient.mk R '' T.interval a b ⊆ Quotient.mk R '' T.interval a' b' := by
  rintro _ ⟨v, vIn, rfl⟩
  rcases T.triangle a a' b vIn with first | tail
  · exact ⟨a', T.left _ _, Quotient.sound (R.trans (R.symm ha) (full ha first))⟩
  rcases T.triangle a' b' b tail with inside | last
  · exact ⟨v, inside, rfl⟩
  · exact ⟨b', T.right _ _, Quotient.sound (full (R.symm hb) last)⟩

private def quotientInterval (full : T.Full R) : Quotient R → Quotient R → Set (Quotient R) :=
  Quotient.lift₂ (fun a b => Quotient.mk R '' T.interval a b)
    (fun _ _ _ _ ha hb => le_antisymm (T.image_subset_representatives R full ha hb)
      (T.image_subset_representatives R full (R.symm ha) (R.symm hb)))

@[simp] private theorem quotientInterval_mk (full : T.Full R) (a b : V) :
    T.quotientInterval R full (Quotient.mk R a) (Quotient.mk R b) =
      Quotient.mk R '' T.interval a b := rfl

def quotient (full : T.Full R) : MedianPretree (Quotient R) where
  interval := T.quotientInterval R full
  left := by
    intro a b
    obtain ⟨a, rfl⟩ := Quotient.exists_rep a
    obtain ⟨b, rfl⟩ := Quotient.exists_rep b
    exact mem_image_of_mem _ (T.left a b)
  symm := by
    intro a b
    obtain ⟨a, rfl⟩ := Quotient.exists_rep a
    obtain ⟨b, rfl⟩ := Quotient.exists_rep b
    simp only [quotientInterval_mk, T.symm a b]
  antisymm := by
    intro a b c bIn cIn
    obtain ⟨a, rfl⟩ := Quotient.exists_rep a
    obtain ⟨c, rfl⟩ := Quotient.exists_rep c
    obtain ⟨b, bIn, rfl⟩ := bIn
    obtain ⟨d, dIn, dEq⟩ := cIn
    rcases (T.triangle a d c) bIn with first | last
    · have same : b = d := T.antisymm first dIn
      exact (congrArg (Quotient.mk R) same).trans dEq
    · have hd : R.r d c := Quotient.exact dEq
      exact (Quotient.sound (R.symm (full hd last))).trans dEq
  linear := by
    intro a b c d cIn dIn
    obtain ⟨a, rfl⟩ := Quotient.exists_rep a
    obtain ⟨b, rfl⟩ := Quotient.exists_rep b
    obtain ⟨c, cIn, rfl⟩ := cIn
    obtain ⟨d, dIn, rfl⟩ := dIn
    exact (T.linear cIn dIn).imp (mem_image_of_mem _) (mem_image_of_mem _)
  split := by
    intro a b c bIn
    obtain ⟨a, rfl⟩ := Quotient.exists_rep a
    obtain ⟨c, rfl⟩ := Quotient.exists_rep c
    obtain ⟨b, bIn, rfl⟩ := bIn
    simp only [quotientInterval_mk, T.split bIn, image_union]
  median := by
    intro a b c
    obtain ⟨a, rfl⟩ := Quotient.exists_rep a
    obtain ⟨b, rfl⟩ := Quotient.exists_rep b
    obtain ⟨c, rfl⟩ := Quotient.exists_rep c
    obtain ⟨m, first, last, both⟩ := T.median a b c
    exact ⟨Quotient.mk R m, mem_image_of_mem _ first, mem_image_of_mem _ last, mem_image_of_mem _ both⟩

@[simp] theorem quotient_interval (full : T.Full R) (a b : V) :
    (T.quotient R full).interval (Quotient.mk R a) (Quotient.mk R b) =
      Quotient.mk R '' T.interval a b := rfl

/-- The relation obtained by identifying the pairs whose images in the
quotient are joined by a finite interval. -/
def derived (full : T.Full R) : Setoid V where
  r a b := ((T.quotient R full).finiteInterval).r (Quotient.mk R a) (Quotient.mk R b)
  iseqv := ⟨fun _ => (T.quotient R full).finiteInterval.refl _,
    fun h => (T.quotient R full).finiteInterval.symm h,
    fun h k => (T.quotient R full).finiteInterval.trans h k⟩

@[simp] theorem derived_iff (full : T.Full R) (a b : V) :
    (T.derived R full).r a b ↔ (Quotient.mk R '' T.interval a b).Finite := Iff.rfl

theorem le_derived (full : T.Full R) : R ≤ T.derived R full := by
  intro a b relation
  have eq : Quotient.mk R a = Quotient.mk R b := Quotient.sound relation
  change ((T.quotient R full).finiteInterval).r (Quotient.mk R a) (Quotient.mk R b)
  simpa only [← eq] using (T.quotient R full).finiteInterval.refl (Quotient.mk R a)

theorem derived_full (full : T.Full R) : T.Full (T.derived R full) := by
  intro a b c finite sub
  exact ((T.derived_iff R full a b).mp finite).subset
    (image_mono (T.initial_subset sub))

theorem discrete_quotient_class_isTree (full : T.Full R) (a : V) :
    ((T.quotient R full).graph.induce
      {q | ((T.quotient R full).interval (Quotient.mk R a) q).Finite}).IsTree :=
  (T.quotient R full).finite_interval_class_isTree (Quotient.mk R a)

#print axioms quotient_interval
#print axioms derived_full
#print axioms discrete_quotient_class_isTree

end WellNestedWordProblem.Pretree.MedianPretree

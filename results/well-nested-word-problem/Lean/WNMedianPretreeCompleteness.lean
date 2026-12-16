import WNCoherentPretree
import WNMedianPretreeQuotient

/-! Closed intervals of the coherent direction model are complete in
their interval order. This property descends through a convex quotient. -/
namespace WellNestedWordProblem.Pretree

open Set

namespace MedianPretree

variable {V : Type*} (T : MedianPretree V)

/-- Every nonempty subset of a closed interval has a least upper bound
for the order starting from the first endpoint. -/
def CompleteIntervals : Prop :=
  ∀ (a b : V) (S : Set V), S ⊆ T.interval a b → S.Nonempty →
    ∃ w ∈ T.interval a b, (∀ x ∈ S, x ∈ T.interval a w) ∧
      ∀ y ∈ T.interval a b, (∀ x ∈ S, x ∈ T.interval a y) → w ∈ T.interval a y

theorem complete_quotient (complete : T.CompleteIntervals)
    (R : Setoid V) (full : T.Full R) : (T.quotient R full).CompleteIntervals := by
  classical
  let Q := T.quotient R full
  let mk := Quotient.mk R
  intro a b S within ⟨s, inS⟩
  obtain ⟨a, rfl⟩ := Quotient.exists_rep a
  obtain ⟨b, rfl⟩ := Quotient.exists_rep b
  let C := T.interval a b ∩ mk ⁻¹' S
  have cne : C.Nonempty := by
    obtain ⟨x, inI, eq⟩ := within inS
    change mk x = s at eq
    have xm : mk x ∈ S := by rw [eq]; exact inS
    exact ⟨x, inI, xm⟩
  obtain ⟨w, wIn, upper, smallest⟩ := complete a b C inter_subset_left cne
  by_cases largest : ∃ y ∈ S, ∀ x ∈ S, x ∈ Q.interval (mk a) y
  · obtain ⟨y, yS, yMax⟩ := largest
    exact ⟨y, within yS, yMax, fun z _ upperQ => upperQ _ yS⟩
  refine ⟨mk w, mem_image_of_mem _ wIn, ?_, ?_⟩
  · intro x xS
    obtain ⟨v, vIn, eq⟩ := within xS
    change mk v = x at eq
    have vm : mk v ∈ S := by rw [eq]; exact xS
    exact ⟨v, upper v ⟨vIn, vm⟩, eq⟩
  · intro y yIn upperQ
    have outside : y ∉ S := fun yS => largest ⟨y, yS, upperQ⟩
    obtain ⟨v, vIn, rfl⟩ := yIn
    have bound (z : V) (zIn : z ∈ C) : z ∈ T.interval a v := by
      rcases T.linear zIn.1 vIn with h | h
      · exact h
      · have vz : mk v ∈ Q.interval (mk a) (mk z) := mem_image_of_mem mk h
        have zv : mk z ∈ Q.interval (mk a) (mk v) := upperQ _ zIn.2
        have eq := Q.antisymm zv vz
        have zS : mk z ∈ S := zIn.2
        have vS : mk v ∈ S := by rw [← eq]; exact zS
        exact (outside vS).elim
    exact ⟨w, smallest v vIn bound, rfl⟩

#print axioms complete_quotient

end MedianPretree

namespace Point

variable {P : Type*} {Direction : P → Type*}
variable {toward : ∀ ⦃p q : P⦄, p ≠ q → Direction p}

private theorem star_antisymm {D : Type*} {a b c : Option D}
    (h : StarBetween a b c) (k : StarBetween a c b) : b = c := by
  grind [StarBetween]

private theorem star_maximum {D : Type*} (a b : Option D) (S : Set (Option D))
    (inside : ∀ x ∈ S, StarBetween a x b) (nonempty : S.Nonempty) :
    ∃ y ∈ S, ∀ x ∈ S, StarBetween a x y := by
  classical
  by_cases atB : b ∈ S
  · exact ⟨b, atB, inside⟩
  by_cases atCentre : none ∈ S
  · refine ⟨none, atCentre, fun x hx => ?_⟩
    rcases (inside x hx).2 with h | h | h
    · exact h ▸ starBetween_left a none
    · exact (atB (h ▸ hx)).elim
    · exact h ▸ starBetween_right a none
  have allA (x) (hx : x ∈ S) : x = a := (inside x hx).2.resolve_right (fun h =>
    h.elim (fun wall => atB (wall ▸ hx)) (fun wall => atCentre (wall ▸ hx)))
  obtain ⟨x, hx⟩ := nonempty
  have atA : a ∈ S := allA x hx ▸ hx
  exact ⟨a, atA, fun x h => allA x h ▸ starBetween_left a a⟩

/-- Coordinatewise maxima are coherent, since any two selected maxima
can be compared in the containing interval. -/
theorem complete_directions : (medianPretree toward).CompleteIntervals := by
  classical
  intro a b S within nonempty
  have coordinate (p : P) :
      ∃ u ∈ S, ∀ x ∈ S, StarBetween (a.val p) (x.val p) (u.val p) := by
    let f := fun x : Point toward => x.val p
    obtain ⟨_, ⟨u, uS, rfl⟩, maximal⟩ := star_maximum (a.val p) (b.val p) (f '' S)
      (by rintro _ ⟨x, xS, rfl⟩; exact (within xS) p) (nonempty.image _)
    exact ⟨u, uS, fun x xS => maximal (f x) (mem_image_of_mem _ xS)⟩
  choose v vS maximum using coordinate
  let w : Point toward :=
    ⟨fun p => (v p).val p, by
      intro p q ne
      rcases between_linear (within (vS p)) (within (vS q)) with pq | qp
      · have same := star_antisymm (pq p) (maximum p (v q) (vS q))
        change (v p).val p = _ ∨ (v q).val q = _
        rw [same]
        exact (v q).property ne
      · have same := star_antisymm (qp q) (maximum q (v p) (vS p))
        change (v p).val p = _ ∨ (v q).val q = _
        rw [same]
        exact (v p).property ne⟩
  refine ⟨w, fun p => (within (vS p)) p, fun x xS p => maximum p x xS, ?_⟩
  intro y _ larger p
  exact (larger (v p) (vS p)) p

#print axioms complete_directions

end Point
end WellNestedWordProblem.Pretree

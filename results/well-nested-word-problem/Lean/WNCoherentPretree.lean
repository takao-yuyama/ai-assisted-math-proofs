import WNCoherentDirections
import WNMedianPretree

namespace WellNestedWordProblem.Pretree

open Set

variable {P : Type*} {Direction : P → Type*}
variable {toward : ∀ ⦃p q : P⦄, p ≠ q → Direction p}

namespace Point

private theorem starMedian_between_last {D : Type*} (a b c : Option D) :
    StarBetween b (starMedian a b c) c := by
  classical
  unfold starMedian
  split_ifs <;> grind [StarBetween]

noncomputable def medianPretree (toward : ∀ ⦃p q : P⦄, p ≠ q → Direction p) :
    MedianPretree (Point toward) where
  interval := interval toward
  left := between_left
  symm a b := Set.ext fun _ => ⟨between_symm, between_symm⟩
  antisymm := between_antisymm
  linear := between_linear
  split := interval_split
  median a b c := by
    let m := median a b c
    have inI : m ∈ interval toward a b ∩ interval toward a c :=
      (interval_inter a b c).symm ▸ between_right a m
    exact ⟨m, inI.1, fun p => starMedian_between_last _ _ _, inI.2⟩

/-- Leaving a centre in any chosen direction preserves coherence. -/
noncomputable def leaveCenter (a : Point toward) (p : P) (atP : a.val p = none)
    (d : Direction p) : Point toward := by
  classical
  refine ⟨Function.update a.val p (some d), ?_⟩
  intro q r ne
  by_cases qp : q = p
  · subst q
    exact Or.inr (by simpa only [Function.update_of_ne (Ne.symm ne)] using center_other a atP ne)
  by_cases rp : r = p
  · subst r
    exact Or.inl (by simpa only [Function.update_of_ne ne] using center_other a atP (Ne.symm ne))
  simpa only [Function.update_of_ne qp, Function.update_of_ne rp] using a.property ne

@[simp] theorem leaveCenter_at (a : Point toward) (p : P) (atP : a.val p = none) (d : Direction p) :
    (leaveCenter a p atP d).val p = some d := by
  classical
  simp [leaveCenter]

theorem leaveCenter_other (a : Point toward) {p q : P} (atP : a.val p = none) (d : Direction p)
    (ne : q ≠ p) : (leaveCenter a p atP d).val q = a.val q := by
  classical
  simp [leaveCenter, Function.update_of_ne ne]

private theorem adjacent_from_centre {a b : Point toward} (edge : (medianPretree toward).graph.Adj a b)
    {p : P} (centre : a.val p = none) (diff : a.val p ≠ b.val p) :
    ∀ q, q ≠ p → a.val q = b.val q := by
  cases target : b.val p with
  | none => exact (diff (centre.trans target.symm)).elim
  | some d =>
    let v := leaveCenter a p centre d
    have vAtQ : v.val p = b.val p := (leaveCenter_at a p centre d).trans target.symm
    have inI : v ∈ (medianPretree toward).interval a b := by
      intro q
      by_cases eq : q = p
      · subst q
        simpa only [vAtQ] using starBetween_right (a.val p) (b.val p)
      · simpa only [show v.val q = a.val q from leaveCenter_other a centre d eq] using
          starBetween_left (a.val q) (b.val q)
    have va : v ≠ a := fun eq => diff ((congrArg (fun x : Point toward => x.val p) eq).symm.trans vAtQ)
    have vb : v = b := (edge.2 inI).resolve_left va
    intro q ne
    exact (leaveCenter_other a centre d ne).symm.trans (congrArg (fun x : Point toward => x.val q) vb)

/-- An edge changes one coordinate, and one of its ends is the centre
there. At all other coordinates the assignments agree. -/
theorem adjacent_iff (centre : P → Point toward) (hit : ∀ p, (centre p).val p = none)
    {a b : Point toward} :
    (medianPretree toward).graph.Adj a b ↔
      ∃ p, a.val p ≠ b.val p ∧ (a.val p = none ∨ b.val p = none) ∧
        ∀ q, q ≠ p → a.val q = b.val q := by
  constructor
  · intro edge
    classical
    obtain ⟨p, diff⟩ : ∃ p, a.val p ≠ b.val p := by
      by_contra no
      push Not at no
      exact edge.1 (Subtype.ext (funext no))
    by_cases ac : a.val p = none
    · exact ⟨p, diff, Or.inl ac, adjacent_from_centre edge ac diff⟩
    by_cases bc : b.val p = none
    · exact ⟨p, diff, Or.inr bc, fun q ne => (adjacent_from_centre edge.symm bc (Ne.symm diff) q ne).symm⟩
    have middle : centre p ∈ (medianPretree toward).interval a b :=
      center_between (centre p) (hit p) diff
    rcases edge.2 middle with left | right
    · exact (ac (left ▸ hit p)).elim
    · exact (bc (right ▸ hit p)).elim
  · rintro ⟨p, diff, centres, agree⟩
    refine ⟨fun e => diff (congrArg (fun t : Point toward => t.val p) e), ?_⟩
    intro v inside
    have equality (c : Point toward) (atP : v.val p = c.val p)
        (outside : ∀ q, q ≠ p → a.val q = c.val q) : v = c := by
      apply Subtype.ext
      apply funext
      intro q
      by_cases eq : q = p
      · subst q
        exact atP
      · exact ((inside q).1 (agree q eq)).trans (outside q eq)
    have toA (h : v.val p = a.val p) : v = a := equality a h (by simp)
    have toB (h : v.val p = b.val p) : v = b := equality b h agree
    rcases (inside p).2 with aSide | bSide | middle
    · exact Or.inl (toA aSide)
    · exact Or.inr (toB bSide)
    · exact centres.elim (fun h => Or.inl (toA (middle.trans h.symm)))
        (fun h => Or.inr (toB (middle.trans h.symm)))

#print axioms medianPretree
#print axioms adjacent_iff
end Point
end WellNestedWordProblem.Pretree

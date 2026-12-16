import KSLeft
import KSRight
import KSWrap

namespace TreeAdjoiningLanguages.KSObstruction

theorem leaf_clear {i j k l : Position} (iAt : Located i) (jAt : Located j)
    (kAt : Located k) (lAt : Located l) (ord : Ordered i j k l)
    (bal : Balanced i j k l) (leaf : Leaf i j k l) : ¬ Blocked i j k l := by
  intro blocked
  simp only [Located, Ordered, Balanced, Leaf, Blocked, amount] at *
  omega


theorem Decomp.avoids {i j k l : Position} (d : Decomp i j k l) :
    ¬ Blocked i j k l := by
  induction d with
  | leaf h leaf => exact leaf_clear h.first h.second h.third h.fourth h.ordered h.balanced leaf
  | left h a b ha hb =>
    intro blocked
    have x := a.conditions
    have y := b.conditions
    exact (left_closed x.first x.second x.fourth y.second y.third y.fourth
      x.ordered y.ordered x.balanced y.balanced h.balanced blocked).elim ha hb
  | right h a b ha hb =>
    intro blocked
    have x := a.conditions
    have y := b.conditions
    exact (right_closed x.first x.second x.third x.fourth y.second y.fourth
      x.ordered y.ordered x.balanced y.balanced h.balanced blocked).elim ha hb
  | wrap h a b ha hb =>
    intro blocked
    have x := a.conditions
    have y := b.conditions
    exact (wrap_closed x.first x.second y.second y.third x.third x.fourth
      x.ordered y.ordered x.balanced y.balanced h.balanced blocked).elim ha hb

theorem word_has_no_two_decomposition (j : Position) : ¬ Decomp (atCut 0) j j (atCut word.length) := by
  intro d
  apply d.avoids
  left
  have start : (atCut 0).a = 0 := by decide
  have finish : (atCut word.length).a = 29 := by decide
  simp only [amount, start, finish]
  omega

end TreeAdjoiningLanguages.KSObstruction


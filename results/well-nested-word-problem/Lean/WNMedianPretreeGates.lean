import WNMedianPretreeCompleteness
import WNMedianPretreeMarkedInterval

/-! Adjacent convex classes in a complete pretree have a distinguished
side if the relation already identifies every finite interval. This is
the orientation used to rule out inversions in the successor tree. -/
namespace WellNestedWordProblem.Pretree.MedianPretree

open Set SimpleGraph

variable {V : Type*} (T : MedianPretree V) (R : Setoid V)

def Gate (a b : Quotient R) (p : V) : Prop :=
  Quotient.mk R p = a ∧
    ∀ x y : V, Quotient.mk R x = a → Quotient.mk R y = b → p ∈ T.interval x y

theorem gate_unique {a b : Quotient R} {p q : V} (hp : T.Gate R a b p) (hq : T.Gate R a b q) : p = q := by
  obtain ⟨y, yb⟩ := Quotient.exists_rep b
  exact T.antisymm (T.symm q y ▸ hp.2 q y hq.1 yb) (T.symm p y ▸ hq.2 p y hp.1 yb)

private theorem same_class_of_mem {x y z : V} (full : T.Full R)
    (same : Quotient.mk R x = Quotient.mk R y) (mid : z ∈ T.interval x y) :
    Quotient.mk R z = Quotient.mk R x :=
  (Quotient.sound (full (Quotient.exact same) mid)).symm

private theorem gate_of_terminal_interval (full : T.Full R) {a b p : V}
    (distinct : Quotient.mk R a ≠ Quotient.mk R b) (pA : Quotient.mk R p = Quotient.mk R a)
    (terminal : ∀ z ∈ T.interval p b, Quotient.mk R z = Quotient.mk R a → z = p) :
    T.Gate R (Quotient.mk R a) (Quotient.mk R b) p := by
  refine ⟨pA, fun x y xA yB => ?_⟩
  obtain ⟨v, vb, by_, vy⟩ := T.median p b y
  have vB := T.same_class_of_mem R full yB.symm by_
  have onlyP (z : V) (zy : z ∈ T.interval p y) (zA : Quotient.mk R z = Quotient.mk R a) : z = p := by
    rcases T.linear zy vy with first | second
    · exact terminal z (T.initial_subset vb first) zA
    · have pa : Quotient.mk R p = Quotient.mk R z := pA.trans zA.symm
      have vA := (T.same_class_of_mem R full pa second).trans pA
      exact (distinct (vA.symm.trans vB)).elim
  obtain ⟨z, zx, xy, zy⟩ := T.median p x y
  have zA := (T.same_class_of_mem R full (pA.trans xA.symm) zx).trans pA
  exact onlyP z zy zA ▸ xy

theorem gate_of_adjacent_classes (full : T.Full R) (complete : T.CompleteIntervals)
    {a b : Quotient R} (edge : (T.quotient R full).graph.Adj a b) :
    (∃ p, T.Gate R a b p) ∨ (∃ p, T.Gate R b a p) := by
  classical
  let Q := T.quotient R full
  let mk := Quotient.mk R
  obtain ⟨a, rfl⟩ := Quotient.exists_rep a
  obtain ⟨b, rfl⟩ := Quotient.exists_rep b
  let left := {x | x ∈ T.interval a b ∧ mk x = mk a}
  have nonempty : left.Nonempty := ⟨a, T.left _ _, rfl⟩
  obtain ⟨w, wI, upper, least⟩ := complete a b left (fun _ h => h.1) nonempty
  have inQuotientInterval : mk w ∈ Q.interval (mk a) (mk b) := mem_image_of_mem mk wI
  have endpoints : mk w = mk a ∨ mk w = mk b := edge.2 inQuotientInterval
  rcases endpoints with wA | wB
  · refine Or.inl ⟨w, T.gate_of_terminal_interval R full edge.1 wA ?_⟩
    intro z zw zA
    have zLeft : z ∈ left := ⟨T.terminal_subset wI zw, zA⟩
    have h : z ∈ T.interval a w ∩ T.interval w b := ⟨upper z zLeft, zw⟩
    exact (T.adjacent_intervals_inter wI ▸ h : z ∈ ({w} : Set V))
  · refine Or.inr ⟨w, T.gate_of_terminal_interval R full edge.1.symm wB ?_⟩
    intro z zw zB
    have zw' : z ∈ T.interval a w := T.symm w a ▸ zw
    have zI : z ∈ T.interval a b := T.initial_subset wI zw'
    have zUpper (x : V) (hx : x ∈ left) : x ∈ T.interval a z := by
      rcases T.linear hx.1 zI with first | last
      · exact first
      · have h : mk z ∈ Q.interval (mk a) (mk x) := mem_image_of_mem mk last
        rw [hx.2, Q.interval_self] at h
        exact (edge.1 ((zB.symm.trans (show mk z = mk a from h)).symm)).elim
    exact T.antisymm zw' (least z zI zUpper)

theorem gates_exclusive (full : T.Full R) (base : T.finiteInterval ≤ R)
    {a b : Quotient R} (edge : (T.quotient R full).graph.Adj a b)
    {p q : V} (left : T.Gate R a b p) (right : T.Gate R b a q) : False := by
  have narrow : T.interval p q ⊆ ({p, q} : Set V) := by
    intro z zIn
    have inside : Quotient.mk R z ∈ (T.quotient R full).interval a b := by
      rw [← left.1, ← right.1]
      exact mem_image_of_mem _ zIn
    rcases edge.2 inside with zA | zB
    · have pIn := left.2 z q zA right.1
      exact Or.inl (T.antisymm (T.symm p q ▸ zIn) (T.symm z q ▸ pIn))
    · have qIn := right.2 z p zB left.1
      exact Or.inr (T.antisymm zIn (T.symm z p ▸ qIn))
  have fin : (T.interval p q).Finite := ((finite_singleton q).insert p).subset narrow
  have eq : Quotient.mk R p = Quotient.mk R q := Quotient.sound (base fin)
  exact edge.1 (left.1.symm.trans (eq.trans right.1))

theorem gate_between_other_neighbors (full : T.Full R)
    {a b c : Quotient R} {p x y : V} (gate : T.Gate R a b p)
    (ab : (T.quotient R full).graph.Adj a b) (ac : (T.quotient R full).graph.Adj a c)
    (diff : b ≠ c) (xb : Quotient.mk R x = b) (yc : Quotient.mk R y = c) :
    p ∈ T.interval y x := by
  let Q := T.quotient R full
  obtain ⟨v, ca, ab', cb⟩ := Q.median c a b
  have seen : a ∈ Q.interval c b := by
    have left : v = c ∨ v = a := ac.symm.2 ca
    rcases left with rfl | eq
    · exact ((ab.2 ab').elim (fun eq => ac.1 eq.symm) (fun eq => diff eq.symm)).elim
    · exact eq ▸ cb
  rw [← xb, ← yc, T.quotient_interval] at seen
  obtain ⟨z, middle, za⟩ := seen
  exact T.terminal_subset middle (gate.2 z x za xb)

#print axioms gate_between_other_neighbors
#print axioms gate_unique
#print axioms gate_of_adjacent_classes
#print axioms gates_exclusive

end WellNestedWordProblem.Pretree.MedianPretree

import WellNestedWordProblem.CubicalGeometry.FillingAllPorts

namespace WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
variable {G I : Type} [Group G] {P : I → Subgroup G} {N : (i : I) → Subgroup (P i)}

def Breaks (P : I → Subgroup G) (d : G → Nat) (u : Coset P) (x t hol : G) : Prop :=
  ∃ (j : I) (h : P j) (a b : G), t=a*(h:G)*b ∧ d a+d b<d t ∧
    (representative P j (x*a)=u ∨ representative P j (x*t*hol*b⁻¹)=u)

def Tape.meets (d : G → Nat) (u : Coset P) (x : G) : Tape P → Prop
  | .nil => False
  | .write a r => r.meets d u (x*a.value)
  | .graft t _ b r => Breaks P d u x t b.walk ∨ b.meets d u (x*t) ∨ r.meets d u (x*t*b.walk*t⁻¹)

theorem Tape.meets_join (d : G → Nat) (u : Coset P) (x : G) (l r : Tape P) :
    (l.join r).meets d u x ↔ l.meets d u x ∨ r.meets d u (x*l.walk) := by
  induction l generalizing x with
  | nil => simp [join,walk,meets]
  | write a l ih => simp [join,walk,meets,ih,mul_assoc]
  | graft t i b l _ ih => simp [join,walk,meets,ih,mul_assoc,or_assoc]

theorem Ported.raw_meets (d : G → Nat) (u : Coset P) (x : G) (s : Ported P) (visit : s.tape.meets d u x) :
    Ported.Visit d u x s := by
  induction s generalizing x with
  | nil => exact visit.elim
  | write a r ih => exact .write a (ih _ visit)
  | graft t i l r s il ir is_ =>
    rcases visit with cut|inner|rest
    · obtain ⟨j,h,a,b,rfl,small,hit|hit⟩ := cut
      · exact .forward x a b j h small i l r s hit
      · exact .backward x a b j h small i l r s (by simpa using hit)
    · rcases (Tape.meets_join _ _ _ _ _).mp inner with h|h
      · exact .left (il _ h)
      · exact .right (ir _ h)
    · exact .rest (is_ _ (by simpa [mul_assoc] using rest))

theorem LeastDiagram.no_matched_cut [∀i,(N i).Normal] [DecidableEq (Coset P)]
    {d : G → Nat} {w : List (Letter P)} {s : Tape P} (best : LeastDiagram N d w s)
    (u : Coset P) (matched : 0<s.hitCount u 1) : ¬s.meets d u 1 := by
  obtain ⟨p,eq,count⟩ := s.choose_ports 1 u
  subst s
  intro cross
  apply best.no_cut_visit u (List.count_pos_iff.mp (count ▸ matched))
  exact p.raw_meets d u 1 cross

#print axioms LeastDiagram.no_matched_cut
end WellNestedWordProblem.CubicalGeometry.Depth.FillingWords

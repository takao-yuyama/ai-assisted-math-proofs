import WellNestedWordProblem.CubicalGeometry.FillingEdits

/-! Detaching the hole at a chosen developed port costs no new cut.
Its cyclically based boundary remains a relation in the same normal
peripheral kernel. All descendants travel with the detached hole. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
variable {G I : Type} [Group G] {P : I → Subgroup G} {N : (i : I) → Subgroup (P i)}

theorem Boundary.split {i : I} {l r : List (Letter P)} (ok : Boundary N i (l++r)) :
    ∃ a b : List (P i), l=a.map (Letter.peripheral i) ∧ r=b.map (Letter.peripheral i) ∧ a.prod*b.prod∈N i := by
  obtain ⟨w,eq,legal⟩ := ok
  refine ⟨w.take l.length,w.drop l.length,?_,?_,?_⟩
  · simpa using congrArg (List.take l.length) eq
  · simpa using congrArg (List.drop l.length) eq
  · simpa [←List.prod_append] using legal

theorem Boundary.turn [∀i,(N i).Normal] {i : I} {l r : List (Letter P)} (ok : Boundary N i (l++r)) :
    Boundary N i (r++l) := by
  obtain ⟨a,b,ha,hb,legal⟩ := ok.split
  have conj := Subgroup.Normal.conj_mem (inferInstance : (N i).Normal) _ legal a.prod⁻¹
  exact ⟨b++a,by simp [ha,hb],by simpa [mul_assoc] using conj⟩

namespace Ported
variable {d : G → Nat} {x : G} {l r s : Ported P}
  {a b c : G} {rh₁ rh₂ rh₃ ah₁ ah₂ ah₃ rc₁ rc₂ rc₃ ac₁ ac₂ ac₃ : Nat}

def branch (t : G) (i : I)
    (e : Change N d (x*t) l.tape a rh₁ ah₁ rc₁ ac₁)
    (f : Change N d (x*t*l.tape.walk) r.tape b rh₂ ah₂ rc₂ ac₂)
    (g : Change N d (x*t*l.tape.walk*r.tape.walk*t⁻¹) s.tape c rh₃ ah₃ rc₃ ac₃) :
    Change N d x (.graft t i l r s : Ported P).tape (a*b*c)
      (rh₁+rh₂+rh₃) (ah₁+ah₂+ah₃) (rc₁+rc₂+rc₃) (ac₁+ac₂+ac₃) :=
  Change.graft t i (e.join f) (by simpa only [Tape.walk_join,mul_assoc] using g)

abbrev Removed (d : G → Nat) (x : G) (s : Ported P) {u : Coset P} (p : Parcel N u) :=
  Change N d x s.tape p.spin⁻¹ (p.body.holes+1) 0 (p.body.cost d) 0

theorem drop_root [∀i,(N i).Normal] (d : G → Nat) (x t : G) (i : I) (l r s : Ported P)
    (ok : (Ported.graft t i l r s).tape.Good N) :
    ∃p : Parcel N (representative P i (x*t*l.tape.walk)), Nonempty (Removed d x (.graft t i l r s) p) := by
  obtain ⟨inner,bound,_⟩ := ok
  obtain ⟨left,right⟩ := (Tape.good_join _ _).mp inner
  rw [Tape.outer_join] at bound
  let p : Parcel N (representative P i (x*t*l.tape.walk)) :=
    ⟨i,_,rfl,r.tape.join l.tape,(Tape.good_join _ _).mpr ⟨right,left⟩,by simpa using bound.turn⟩
  refine ⟨p,⟨⟨s.tape,rfl,?_,fun h => h.2.2,?_,?_⟩⟩⟩
  · simp only [p,Parcel.spin,tape,Tape.walk,Tape.walk_join]; group
  · simp [p,tape,Tape.holes]; omega
  · simp [p,tape,Tape.cost]; omega

theorem remove [∀i,(N i).Normal] (d : G → Nat) (s : Ported P) (x : G) (ok : s.tape.Good N)
    (u : Coset P) (present : u∈s.ports x) : ∃ p : Parcel N u, Nonempty (Removed d x s p) := by
  induction s generalizing x with
  | nil => contradiction
  | write a r ih =>
    obtain ⟨p,⟨e⟩⟩ := ih (x*a.value) ok present
    exact ⟨p,⟨e.write a⟩⟩
  | graft t i l r s il ir is_ =>
    obtain ⟨inner,_,rest⟩ := ok
    obtain ⟨left,right⟩ := (Tape.good_join _ _).mp inner
    let y := x*t*l.tape.walk
    let z := y*r.tape.walk*t⁻¹
    simp only [ports,List.mem_append,List.mem_cons] at present
    rcases present with (hs|hr)|here|hl
    · obtain ⟨p,⟨e⟩⟩ := is_ z rest hs
      refine ⟨p,⟨?_⟩⟩
      simpa [Removed] using branch t i (Change.identity N d _ l.tape) (Change.identity N d _ r.tape) e
    · obtain ⟨p,⟨e⟩⟩ := ir y right hr
      refine ⟨p,⟨?_⟩⟩
      simpa [Removed] using branch t i (Change.identity N d _ l.tape) e (Change.identity N d _ s.tape)
    · subst u
      exact drop_root d x t i l r s ⟨inner,‹Boundary N i _›,rest⟩
    · obtain ⟨p,⟨e⟩⟩ := il (x*t) left hl
      refine ⟨p,⟨?_⟩⟩
      simpa [Removed] using branch t i e (Change.identity N d _ r.tape) (Change.identity N d _ s.tape)

end Ported
#print axioms Ported.remove
end WellNestedWordProblem.CubicalGeometry.Depth.FillingWords

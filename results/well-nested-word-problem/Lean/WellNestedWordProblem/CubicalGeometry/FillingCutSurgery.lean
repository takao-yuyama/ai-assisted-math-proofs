import WellNestedWordProblem.CubicalGeometry.FillingExposeCuts

/-! Any matched peripheral letter on any branch of a least cut tree
would expose a dummy hole and permit a cost-preserving merge. Hence
every cut avoids every chosen peripheral port of the diagram. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
variable {G I : Type} [Group G] {P : I → Subgroup G} {N : (i : I) → Subgroup (P i)}
namespace Ported

inductive Visit (d : G → Nat) (u : Coset P) : G → Ported P → Prop
  | forward (x a b : G) (j : I) (h : P j) (cheap : d a+d b<d (a*(h:G)*b))
      (i : I) (l r s : Ported P) (hit : representative P j (x*a)=u) :
      Visit d u x (.graft (a*(h:G)*b) i l r s)
  | backward (x a b : G) (j : I) (h : P j) (cheap : d a+d b<d (a*(h:G)*b))
      (i : I) (l r s : Ported P) (hit : representative P j (x*(a*(h:G)*b)*(l.tape.walk*r.tape.walk)*b⁻¹)=u) :
      Visit d u x (.graft (a*(h:G)*b) i l r s)
  | write {x : G} (a : Letter P) {r} (v : Visit d u (x*a.value) r) : Visit d u x (.write a r)
  | left {x t : G} {i : I} {l r s} (v : Visit d u (x*t) l) : Visit d u x (.graft t i l r s)
  | right {x t : G} {i : I} {l r s} (v : Visit d u (x*t*l.tape.walk) r) : Visit d u x (.graft t i l r s)
  | rest {x t : G} {i : I} {l r s} (v : Visit d u (x*t*l.tape.walk*r.tape.walk*t⁻¹) s) :
      Visit d u x (.graft t i l r s)

theorem Visit.exposed [DecidableEq (Coset P)] {d : G → Nat} {u : Coset P} {x : G} {s : Ported P}
    (visit : Visit d u x s) : ∃ t, Exposure N d x u s t := by
  induction visit with
  | forward x a b j h small i l r s hit => exact hit ▸ expose_forward d x a b j h small i l r s
  | backward x a b j h small i l r s hit => exact hit ▸ expose_backward d x a b j h small i l r s
  | write a _ ih =>
    obtain ⟨t,e⟩ := ih
    exact ⟨.write a t,congrArg (a::·) e.outer,congrArg (a.value*·) e.walk,e.legal,e.count,e.cuts,e.ports⟩
  | @left x t i l r s _ ih =>
    obtain ⟨a,e⟩ := ih
    refine ⟨.graft t i a r s,rfl,?_,?_,?_,?_,?_⟩
    · simp [tape,Tape.walk,e.walk]
    · rintro ⟨inner,bound,rest⟩
      obtain ⟨gl,gr⟩ := (Tape.good_join _ _).mp inner
      exact ⟨(Tape.good_join _ _).mpr ⟨e.legal gl,gr⟩,by simpa [e.outer] using bound,rest⟩
    · simp [tape,Tape.holes,e.count]; omega
    · simp [tape,Tape.cost]; have := e.cuts; omega
    · simp only [ports,e.walk,List.count_append,List.count_cons,e.ports]; omega
  | @right x t i l r s _ ih =>
    obtain ⟨a,e⟩ := ih
    refine ⟨.graft t i l a s,rfl,?_,?_,?_,?_,?_⟩
    · simp [tape,Tape.walk,e.walk]
    · rintro ⟨inner,bound,rest⟩
      obtain ⟨gl,gr⟩ := (Tape.good_join _ _).mp inner
      exact ⟨(Tape.good_join _ _).mpr ⟨gl,e.legal gr⟩,by simpa [e.outer] using bound,rest⟩
    · simp [tape,Tape.holes,e.count]; omega
    · simp [tape,Tape.cost]; have := e.cuts; omega
    · simp only [ports,e.walk,List.count_append,List.count_cons,e.ports]; omega
  | @rest x t i l r s _ ih =>
    obtain ⟨a,e⟩ := ih
    refine ⟨.graft t i l r a,e.outer,?_,?_,?_,?_,?_⟩
    · simp [tape,Tape.walk,e.walk]
    · rintro ⟨inner,bound,rest⟩; exact ⟨inner,bound,e.legal rest⟩
    · simp [tape,Tape.holes,e.count]; omega
    · simp [tape,Tape.cost]; have := e.cuts; omega
    · simp only [ports,List.count_append,List.count_cons,e.ports]; omega

end Ported

theorem LeastDiagram.no_cut_visit [∀i,(N i).Normal] {d : G → Nat} {w : List (Letter P)} {s : Ported P}
    (best : LeastDiagram N d w s.tape) (u : Coset P) (port : u∈s.ports 1) : ¬Ported.Visit d u 1 s := by
  classical
  intro encounter
  obtain ⟨new,e⟩ := encounter.exposed (N:=N)
  have dup : ¬(new.ports 1).Nodup := by
    intro nd
    have unit := List.nodup_iff_count_le_one.mp nd u
    have pos := List.count_pos_iff.mpr port
    rw [e.ports] at unit
    omega
  obtain ⟨fix_⟩ := Ported.merge d new 1 (e.legal best.typed) dup
  have diag : Diagram N w fix_.result :=
    ⟨fix_.outside.trans (e.outer.trans best.outside),by simpa [e.walk,best.closed] using fix_.evaluation,
      fix_.legal (e.legal best.typed)⟩
  have eq : fix_.result.holes=s.tape.holes := by have := fix_.count; have := e.count; omega
  have low := best.leastCuts _ diag eq
  have up := fix_.length
  have strict := e.cuts
  omega

#print axioms LeastDiagram.no_cut_visit
end WellNestedWordProblem.CubicalGeometry.Depth.FillingWords

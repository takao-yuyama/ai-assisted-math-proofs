import WellNestedWordProblem.CubicalGeometry.FillingDetachPorts

/-! Absorbing a detached boundary at a port in its own developed
coset. The two joining letters enter the receiving peripheral
boundary, so they contribute no length to the cut system. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
variable {G I : Type} [Group G] {P : I → Subgroup G} {N : (i : I) → Subgroup (P i)}

theorem Boundary.insert_inside [∀i,(N i).Normal] {i : I} {l r w : List (Letter P)}
    (frame : Boundary N i (l++r)) (extra : Boundary N i w) : Boundary N i (l++w++r) := by
  obtain ⟨a,b,ha,hb,ab⟩ := frame.split
  obtain ⟨c,hc,ok⟩ := extra
  have conj := Subgroup.Normal.conj_mem (inferInstance : (N i).Normal) _ ok a.prod
  refine ⟨a++c++b,by simp [ha,hb,hc],?_⟩
  simpa [mul_assoc] using (N i).mul_mem conj ab

theorem Parcel.strip [∀i,(N i).Normal] {u : Coset P} (p : Parcel N u) (i : I) (y : G)
    (hit : representative P i y=u) :
    ∃ z : Tape P, z.Good N ∧ Boundary N i z.outer ∧ y*z.walk=p.spin*y ∧
      z.holes=p.body.holes ∧ ∀d,z.cost d=p.body.cost d := by
  obtain ⟨j,v,port,b,good,legal⟩ := p
  obtain rfl : i=j := congrArg Coset.label (hit.trans port.symm)
  let h : P i := ⟨y⁻¹*v,QuotientGroup.eq.mp (coset_mk_inj P i (hit.trans port.symm))⟩
  let z : Tape P := .write (.peripheral i h) (b.join (.write (.peripheral i h⁻¹) .nil))
  refine ⟨z,(Tape.good_join _ _).mpr ⟨good,trivial⟩,?_,?_,?_,?_⟩
  · obtain ⟨w,eq,mem⟩ := legal
    refine ⟨h::(w++[h⁻¹]),by simp [z,Tape.outer,eq],?_⟩
    have conj := Subgroup.Normal.conj_mem (inferInstance : (N i).Normal) _ mem h
    simpa [mul_assoc] using conj
  · simp only [z,Tape.walk,Tape.walk_join,Letter.value,Subgroup.coe_inv,mul_one,Parcel.spin,h]; group
  · simp [z,Tape.holes]
  · intro d; simp [z,Tape.cost]

namespace Ported
variable {d : G → Nat} {x : G} {l r s : Ported P}
  {a b c : G} {rh₁ rh₂ rh₃ ah₁ ah₂ ah₃ rc₁ rc₂ rc₃ ac₁ ac₂ ac₃ : Nat}

/-- The hole is absorbed between the two original parts of the
receiving boundary. Other disjoint edits may occur in either part. -/
theorem absorb_branch [∀i,(N i).Normal] (t : G) (i : I) {u : Coset P}
    (p : Parcel N u) (port : representative P i (x*t*l.tape.walk)=u)
    (e : Change N d (x*t) l.tape a rh₁ ah₁ rc₁ ac₁)
    (f : Change N d (x*t*l.tape.walk) r.tape b rh₂ ah₂ rc₂ ac₂)
    (g : Change N d (x*t*l.tape.walk*r.tape.walk*t⁻¹) s.tape c rh₃ ah₃ rc₃ ac₃) :
    Nonempty (Change N d x (.graft t i l r s : Ported P).tape (a*p.spin*b*c)
      (rh₁+rh₂+rh₃) (ah₁+p.body.holes+ah₂+ah₃) (rc₁+rc₂+rc₃) (ac₁+p.body.cost d+ac₂+ac₃)) := by
  let y := x*t*l.tape.walk
  obtain ⟨z,good,legal,ins,nh,cost⟩ := p.strip i y port
  have val : z.walk=y⁻¹*p.spin*y := by rw [←mul_left_cancel_iff (a:=y),ins]; group
  let newbody := (e.result.join z).join f.result
  refine ⟨⟨.graft t i newbody g.result,g.outside,?_,?_,?_,?_⟩⟩
  · simp only [tape,Tape.walk,newbody,Tape.walk_join,e.raw,f.raw,g.raw,val,y]; group
  · rintro ⟨bodyok,frame,rest⟩
    obtain ⟨gl,gr⟩ := (Tape.good_join _ _).mp bodyok
    rw [Tape.outer_join] at frame
    refine ⟨by simp [newbody,e.legal gl,f.legal gr,good],?_,g.legal rest⟩
    simpa [newbody,e.outside,f.outside] using frame.insert_inside legal
  · simp only [tape,Tape.holes,newbody,Tape.holes_join,nh]
    have := e.count; have := f.count; have := g.count; omega
  · simp only [tape,Tape.cost,newbody,Tape.cost_join,cost]
    have := e.length; have := f.length; have := g.length; omega

abbrev Inserted (d : G → Nat) (x : G) (s : Ported P) {u : Coset P} (p : Parcel N u) :=
  Change N d x s.tape p.spin 0 p.body.holes 0 (p.body.cost d)

theorem absorb [∀i,(N i).Normal] (d : G → Nat) (s : Ported P) (x : G) (u : Coset P)
    (present : u∈s.ports x) (p : Parcel N u) : Nonempty (Inserted d x s p) := by
  induction s generalizing x with
  | nil => contradiction
  | write a r ih =>
    obtain ⟨e⟩ := ih (x*a.value) present
    exact ⟨e.write a⟩
  | graft t i l r s il ir is_ =>
    let y := x*t*l.tape.walk
    let z := y*r.tape.walk*t⁻¹
    simp only [ports,List.mem_append,List.mem_cons] at present
    rcases present with (hs|hr)|here|hl
    · obtain ⟨e⟩ := is_ z hs
      exact ⟨by simpa [Inserted] using branch t i (Change.identity N d _ l.tape) (Change.identity N d _ r.tape) e⟩
    · obtain ⟨e⟩ := ir y hr
      exact ⟨by simpa [Inserted] using branch t i (Change.identity N d _ l.tape) e (Change.identity N d _ s.tape)⟩
    · obtain ⟨e⟩ := absorb_branch t i p here.symm (Change.identity N d _ l.tape)
        (Change.identity N d _ r.tape) (Change.identity N d _ s.tape)
      exact ⟨by simpa [Inserted] using e⟩
    · obtain ⟨e⟩ := il (x*t) hl
      exact ⟨by simpa [Inserted] using branch t i e (Change.identity N d _ r.tape) (Change.identity N d _ s.tape)⟩

end Ported
#print axioms Ported.absorb
end WellNestedWordProblem.CubicalGeometry.Depth.FillingWords

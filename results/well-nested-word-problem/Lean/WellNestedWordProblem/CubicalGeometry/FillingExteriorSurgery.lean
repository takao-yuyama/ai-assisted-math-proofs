import WellNestedWordProblem.CubicalGeometry.FillingBoundaryContact

/-! Matching an exterior peripheral letter consumes one hole. Its
replacement has the same image in that peripheral's quotient, and
the other exterior letters are preserved in their original order. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
variable {G I : Type} [Group G] {P : I → Subgroup G} {N : (i : I) → Subgroup (P i)}

theorem Tape.split_external (s : Tape P) (x y : G) (a : Letter P) (at_ : (y,a)∈s.sites x) :
    ∃ l r : Tape P, s=l.join (.write a r) ∧ x*l.walk=y := by
  induction s generalizing x with
  | nil => contradiction
  | write e s ih =>
    rcases List.mem_cons.mp at_ with same|rest
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
      exact ⟨.nil,s,rfl,by simp [walk]⟩
    · obtain ⟨l,r,eq,loc⟩ := ih (x*e.value) rest
      exact ⟨.write e l,r,congrArg (write e) eq,by simpa [walk,mul_assoc] using loc⟩
  | graft t i b s _ ih =>
    obtain ⟨l,r,eq,loc⟩ := ih (x*t*b.walk*t⁻¹) at_
    exact ⟨.graft t i b l,r,congrArg (graft t i b) eq,by simpa [walk,mul_assoc] using loc⟩

private theorem remove_matching [∀i,(N i).Normal] [DecidableEq (Coset P)] (s : Tape P) (x : G) (u : Coset P)
    (good : s.Good N) (hits : 0<s.hitCount u x) :
    ∃p : Parcel N u, Nonempty (Change N (fun _ => 0) x s p.spin⁻¹ (p.body.holes+1) 0 (p.body.cost (fun _ => 0)) 0) := by
  obtain ⟨q,eq,c⟩ := s.choose_ports x u
  subst s
  exact Ported.remove _ q x good u (List.count_pos_iff.mp (c ▸ hits))

theorem change_exterior [∀i,(N i).Normal] [DecidableEq (Coset P)] (s : Tape P) (good : s.Good N) (closed : s.walk=1)
    (u : Coset P) (hits : 0<s.hitCount u 1) (exterior : u∈(s.sites 1).filterMap Tape.siteTag) :
    ∃ (l r : List (Letter P)) (i : I) (h k : P i), s.outer=l++.peripheral i h::r ∧ k*h⁻¹∈N i ∧
      ∃fs : List (Hole P N), fs.length+1=s.holes ∧ product fs*read (l++.peripheral i k::r)=1 := by
  classical
  obtain ⟨⟨y,a⟩,loc,tag⟩ := List.mem_filterMap.mp exterior
  cases a with
  | ordinary e => contradiction
  | peripheral i h =>
    change some (representative P i y)=some u at tag
    have here := Option.some.inj tag
    obtain ⟨l,r,eq,place⟩ := s.split_external 1 y _ loc
    subst s
    simp only [one_mul] at place
    subst y
    obtain ⟨gl,gr⟩ := (Tape.good_join _ _).mp good
    simp only [Tape.hitCount_join,Tape.hitCount,one_mul,Letter.value] at hits
    let actual := l.walk*(h:G)
    have changes :
        ∃ (p : Parcel N u) (L R : Tape P), L.outer=l.outer ∧ R.outer=r.outer ∧ L.Good N ∧ R.Good N ∧
          L.holes+p.body.holes+R.holes+1=l.holes+r.holes ∧
          ∀ z : Tape P, l.walk*z.walk=p.spin*l.walk →
            L.walk*z.walk*(h:G)*R.walk=l.walk*(h:G)*r.walk := by
      by_cases carry : 0<l.hitCount u 1
      · obtain ⟨p,⟨e⟩⟩ := remove_matching l 1 u gl carry
        refine ⟨p,e.result,r,e.outside,rfl,e.legal gl,gr,by have := e.count; omega,?_⟩
        intro z ins
        have e0 : e.result.walk=p.spin⁻¹*l.walk := by simpa using e.evaluation
        rw [e0,show p.spin⁻¹*l.walk*z.walk=p.spin⁻¹*(l.walk*z.walk) by group,ins]; group
      · obtain ⟨p,⟨e⟩⟩ := remove_matching r actual u gr (by dsimp [actual]; omega)
        refine ⟨p,l,e.result,rfl,e.outside,gl,e.legal gr,by have := e.count; omega,?_⟩
        intro z ins
        have e0 := e.raw
        dsimp only [actual] at e0
        rw [e0,ins]; group
    obtain ⟨p,L,R,Lo,Ro,gL,gR,num,move⟩ := changes
    obtain ⟨z,gz,⟨v,ze,vN⟩,ins,zn,_⟩ := p.strip i l.walk here
    let nt := (L.join z).join (.write (.peripheral i h) R)
    have valid : nt.Good N := (Tape.good_join _ _).mpr ⟨(Tape.good_join _ _).mpr ⟨gL,gz⟩,gR⟩
    obtain ⟨fs,_,len,eval⟩ := Ported.extract (Ported.standard nt) 1 (by simpa using valid)
    simp only [Ported.tape_standard,one_mul] at len eval
    have n : fs.length+1=(l.join (.write (.peripheral i h) r)).holes := by
      simp [nt,zn,Tape.holes] at len ⊢; omega
    have val : nt.walk=1 := by
      have old : l.walk*(h:G)*r.walk=1 := by simpa [Tape.walk,Letter.value,mul_assoc] using closed
      simpa [nt,Tape.walk,Letter.value,mul_assoc] using (move z ins).trans old
    refine ⟨l.outer,r.outer,i,h,v.prod*h,by simp [Tape.outer],by simpa using vN,fs,n,?_⟩
    rw [val] at eval
    have external : read nt.outer=read (l.outer++.peripheral i (v.prod*h)::r.outer) := by
      simp [nt,Tape.outer,Lo,Ro,ze,pure_read,Letter.value,mul_assoc]
    rwa [external] at eval

#print axioms change_exterior
end WellNestedWordProblem.CubicalGeometry.Depth.FillingWords

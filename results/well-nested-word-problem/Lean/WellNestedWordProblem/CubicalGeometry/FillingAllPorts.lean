import WellNestedWordProblem.CubicalGeometry.FillingCutSurgery

/-! Simultaneous choice of every hole that can meet a specified
translated peripheral. Positions are all actual slots on that
hole's own boundary, before or after a subtree attachment. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
variable {G I : Type} [Group G] {P : I → Subgroup G} {N : (i : I) → Subgroup (P i)}

namespace Tape
def size : Tape P → Nat
  | .nil => 0
  | .write _ r => r.size+1
  | .graft _ _ b r => b.size+r.size+1

@[simp] theorem size_join (l r : Tape P) : (l.join r).size=l.size+r.size := by
  induction l with
  | nil => simp [join,size]
  | write a l ih => simp [join,size,ih]; omega
  | graft t i b l _ ih => simp [join,size,ih]; omega

def slots (x : G) : Tape P → List G
  | .nil => [x]
  | .write a r => x::r.slots (x*a.value)
  | .graft t _ b r => x::r.slots (x*t*b.walk*t⁻¹)

theorem slots_split (s : Tape P) (x y : G) (mem : y∈s.slots x) :
    ∃l r : Tape P, s=l.join r ∧ x*l.walk=y := by
  induction s generalizing x with
  | nil => exact ⟨.nil,.nil,rfl,by simpa [walk] using (List.mem_singleton.mp mem).symm⟩
  | write a s ih =>
    rcases List.mem_cons.mp mem with e|tail
    · exact ⟨.nil,_,rfl,by simp [walk,e]⟩
    · obtain ⟨l,r,eq,val⟩ := ih (x*a.value) tail
      refine ⟨.write a l,r,congrArg (Tape.write a) eq,?_⟩
      simpa [walk,mul_assoc] using val
  | graft t i b s _ ih =>
    rcases List.mem_cons.mp mem with e|tail
    · exact ⟨.nil,_,rfl,by simp [walk,e]⟩
    · obtain ⟨l,r,eq,val⟩ := ih (x*t*b.walk*t⁻¹) tail
      refine ⟨.graft t i b l,r,congrArg (Tape.graft t i b) eq,?_⟩
      simpa [walk,mul_assoc] using val

def possible (i : I) (u : Coset P) (x : G) (s : Tape P) :=
  u∈(s.slots x).map (representative P i)

noncomputable def hitCount [DecidableEq (Coset P)] (u : Coset P) (x : G) : Tape P → Nat
  | .nil => 0
  | .write a r => r.hitCount u (x*a.value)
  | .graft t i b r => (if u∈(b.slots (x*t)).map (representative P i) then 1 else 0)+
      b.hitCount u (x*t)+r.hitCount u (x*t*b.walk*t⁻¹)

@[simp] theorem hitCount_join [DecidableEq (Coset P)] (l r : Tape P) (u : Coset P) (x : G) :
    (l.join r).hitCount u x=l.hitCount u x+r.hitCount u (x*l.walk) := by
  induction l generalizing x with
  | nil => simp [join,walk,hitCount]
  | write a l ih => simp [join,walk,hitCount,ih,mul_assoc]
  | graft g i b l _ ih =>
    simp [join,walk,hitCount,ih,mul_assoc]
    omega

theorem choose_ports [DecidableEq (Coset P)] (s : Tape P) (x : G) (u : Coset P) :
    ∃p : Ported P, p.tape=s ∧ (p.ports x).count u=s.hitCount u x := by
  classical
  have induction_ (n : Nat) (s : Tape P) (bound : s.size≤n) (x : G) :
      ∃p : Ported P, p.tape=s ∧ (p.ports x).count u=s.hitCount u x := by
    induction n generalizing x s with
    | zero =>
      cases s with
      | nil => exact ⟨.nil,rfl,rfl⟩
      | write => simp [size] at bound
      | graft => simp [size] at bound
    | succ n ih =>
      cases s with
      | nil => exact ⟨.nil,rfl,rfl⟩
      | write a r =>
        obtain ⟨p,eq,val⟩ := ih r (by simp [size] at bound; omega) (x*a.value)
        exact ⟨.write a p,congrArg (Tape.write a) eq,val⟩
      | graft t i b s =>
        let includes := u∈(b.slots (x*t)).map (representative P i)
        have slice : ∃l r : Tape P, b=l.join r ∧ (includes ↔ representative P i (x*t*l.walk)=u) := by
          by_cases yes : includes
          · obtain ⟨z,hz,eq⟩ := List.mem_map.mp yes
            obtain ⟨l,r,shape,read⟩ := slots_split b _ _ hz
            exact ⟨l,r,shape,⟨fun _ => read ▸ eq,fun _ => yes⟩⟩
          · refine ⟨.nil,b,rfl,⟨fun bad => (yes bad).elim,?_⟩⟩
            intro eq
            apply List.mem_map.mpr
            refine ⟨x*t,?_,by simpa [walk] using eq⟩
            cases b <;> simp [slots]
        obtain ⟨l,r,shape,hit⟩ := slice
        have sz := congrArg size shape
        simp only [size_join] at sz
        change b.size+s.size+1≤n+1 at bound
        obtain ⟨pl,el,cl⟩ := ih l (by omega) (x*t)
        obtain ⟨pr,er,cr⟩ := ih r (by omega) (x*t*l.walk)
        obtain ⟨ps,es,cs⟩ := ih s (by omega) (x*t*b.walk*t⁻¹)
        refine ⟨.graft t i pl pr ps,by simp [Ported.tape,el,er,es,shape],?_⟩
        have bw : b.walk=l.walk*r.walk := by rw [shape,walk_join]
        simp only [Ported.ports,List.count_append,List.count_cons,el,er,cl,cr,hitCount]
        rw [show x*t*l.walk*r.walk*t⁻¹=x*t*b.walk*t⁻¹ by rw [bw]; group,cs]
        change _=(if includes then 1 else 0)+b.hitCount u (x*t)+_
        have subcount : b.hitCount u (x*t)=l.hitCount u (x*t)+r.hitCount u (x*t*l.walk) := by rw [shape,hitCount_join]
        rw [subcount]
        by_cases mark : includes
        · simp [mark,hit.mp mark]; omega
        · have ne := mt hit.mpr mark
          simp [mark,ne,Ne.symm ne]; omega
  exact induction_ s.size s le_rfl x

end Tape
theorem LeastDiagram.at_most_one_hole [∀i,(N i).Normal] [DecidableEq (Coset P)]
    {d : G → Nat} {w : List (Letter P)} {s : Tape P} (best : LeastDiagram N d w s) (u : Coset P) :
    s.hitCount u 1≤1 := by
  obtain ⟨p,eq,count⟩ := s.choose_ports 1 u
  rw [←count]; exact List.nodup_iff_count_le_one.mp (best.ports_distinct p eq) _

#print axioms LeastDiagram.at_most_one_hole
end WellNestedWordProblem.CubicalGeometry.Depth.FillingWords

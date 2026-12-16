import WellNestedWordProblem.CubicalGeometry.FillingAbsorbPorts

/-! Two holes with matching chosen ports can be merged without increasing
the total cut length. The donor is chosen outside the recipient's ancestor
chain. Detachment, cyclic rotation and absorption leave the outside
word and the unfilled group product unchanged. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
variable {G I : Type} [Group G] {P : I → Subgroup G} {N : (i : I) → Subgroup (P i)}

def Change.oneLess {d : G → Nat} {x : G} {s : Tape P} {g : G} {rh ah rc ac : Nat}
    (e : Change N d x s g rh ah rc ac) (unit : g=1) (one : rh=ah+1) (cost : ac≤rc) :
    Change N d x s 1 1 0 0 0 :=
  ⟨e.result,e.outside,unit ▸ e.evaluation,e.legal,by have := e.count; omega,by have := e.length; omega⟩

private theorem repeats {A : Type} (s r l : List A) (u : A) (bad : ¬(s++r++u::l).Nodup)
    (ns : s.Nodup) (nr : r.Nodup) (nl : l.Nodup) :
    u∈s ∨ u∈r ∨ u∈l ∨ (∃v∈s,v∈r) ∨ (∃v∈s,v∈l) ∨ ∃v∈r,v∈l := by
  classical
  by_contra! no
  obtain ⟨us,ur,ul,sr,sl,rl⟩ := no
  apply bad
  apply List.nodup_append.mpr
  refine ⟨List.nodup_append.mpr ⟨ns,nr,fun a ha b hb eq => sr a ha (eq ▸ hb)⟩,List.nodup_cons.mpr ⟨ul,nl⟩,?_⟩
  intro a ha b hb eq
  subst b
  rcases List.mem_cons.mp hb with rfl|hm
  · exact (List.mem_append.mp ha).elim us ur
  · exact (List.mem_append.mp ha).elim (fun hx => sl a hx hm) (fun hx => rl a hx hm)

namespace Ported
theorem merge [∀i,(N i).Normal] (d : G → Nat) (s : Ported P) (x : G) (ok : s.tape.Good N)
    (bad : ¬(s.ports x).Nodup) : Nonempty (Change N d x s.tape 1 1 0 0 0) := by
  classical
  induction s generalizing x with
  | nil => exact (bad (by simp [ports])).elim
  | write a r ih =>
    obtain ⟨e⟩ := ih (x*a.value) ok bad
    exact ⟨e.write a⟩
  | graft t i l r s il ir is_ =>
    let y := x*t*l.tape.walk
    let z := y*r.tape.walk*t⁻¹
    let u := representative P i y
    let idL := Change.identity N d (x*t) l.tape
    let idR := Change.identity N d y r.tape
    let idS := Change.identity N d z s.tape
    obtain ⟨inner,_,rest⟩ := ok
    obtain ⟨left,right⟩ := (Tape.good_join _ _).mp inner
    by_cases ns : (s.ports z).Nodup
    · by_cases nr : (r.ports y).Nodup
      · by_cases nl : (l.ports (x*t)).Nodup
        · rcases repeats (s.ports z) (r.ports y) (l.ports (x*t)) u bad ns nr nl
            with us|ur|ul|⟨v,vs,vr⟩|⟨v,vs,vl⟩|⟨v,vr,vl⟩
          · obtain ⟨p,⟨e⟩⟩ := remove d s z rest u us
            obtain ⟨f⟩ := absorb_branch t i p rfl idL idR e
            exact ⟨f.oneLess (by simp) (by omega) (by omega)⟩
          · obtain ⟨p,⟨e⟩⟩ := remove d r y right u ur
            obtain ⟨f⟩ := absorb_branch t i p rfl idL e idS
            exact ⟨f.oneLess (by simp) (by omega) (by omega)⟩
          · obtain ⟨p,⟨e⟩⟩ := remove d l (x*t) left u ul
            obtain ⟨f⟩ := absorb_branch t i p rfl e idR idS
            exact ⟨f.oneLess (by simp) (by omega) (by omega)⟩
          · obtain ⟨p,⟨e⟩⟩ := remove d s z rest v vs
            obtain ⟨f⟩ := absorb d r y v vr p
            exact ⟨(branch t i idL f e).oneLess (by simp) (by omega) (by omega)⟩
          · obtain ⟨p,⟨e⟩⟩ := remove d s z rest v vs
            obtain ⟨f⟩ := absorb d l (x*t) v vl p
            exact ⟨(branch t i f idR e).oneLess (by simp) (by omega) (by omega)⟩
          · obtain ⟨p,⟨e⟩⟩ := remove d r y right v vr
            obtain ⟨f⟩ := absorb d l (x*t) v vl p
            exact ⟨(branch t i f e idS).oneLess (by simp) (by omega) (by omega)⟩
        · obtain ⟨e⟩ := il (x*t) left nl
          exact ⟨by simpa using branch t i e idR idS⟩
      · obtain ⟨e⟩ := ir y right nr
        exact ⟨by simpa using branch t i idL e idS⟩
    · obtain ⟨e⟩ := is_ z rest ns
      exact ⟨by simpa using branch t i idL idR e⟩

#print axioms merge
end Ported
end WellNestedWordProblem.CubicalGeometry.Depth.FillingWords

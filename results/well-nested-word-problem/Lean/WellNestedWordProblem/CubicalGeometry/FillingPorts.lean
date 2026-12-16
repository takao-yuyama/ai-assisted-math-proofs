import WellNestedWordProblem.CubicalGeometry.FillingTapes

/-! Choosing a port on each hole gives one conjugate in the normal
closure based at its actual developed vertex. This works for arbitrary
ports simultaneously, including holes nested inside other cuts. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
variable {G I : Type} [Group G] {P : I → Subgroup G} {N : (i : I) → Subgroup (P i)}

inductive Ported (P : I → Subgroup G)
  | nil
  | write (a : Letter P) (rest : Ported P)
  | graft (g : G) (i : I) (before after rest : Ported P)

namespace Ported
def tape : Ported P → Tape P
  | .nil => .nil
  | .write a r => .write a r.tape
  | .graft t i l r s => .graft t i (l.tape.join r.tape) s.tape

def standard : Tape P → Ported P
  | .nil => .nil
  | .write a r => .write a (standard r)
  | .graft t i b r => .graft t i .nil (standard b) (standard r)

@[simp] theorem tape_standard (s : Tape P) : (standard s).tape=s := by
  induction s with
  | nil => rfl
  | write a s ih => simp [standard,tape,ih]
  | graft t i b r ih ir => simp [standard,tape,Tape.join,ih,ir]

def ports (x : G) : Ported P → List (Coset P)
  | .nil => []
  | .write a r => r.ports (x*a.value)
  | .graft t i l r s =>
    let y := x*t*l.tape.walk
    s.ports (y*r.tape.walk*t⁻¹) ++ r.ports y ++
      (representative P i y)::l.ports (x*t)

private theorem read_peripheral (i : I) (a : List (P i)) : read (a.map (Letter.peripheral i))=(a.prod:G) := by
  induction a with
  | nil => simp [read]
  | cons h w ih => simp [Letter.value,ih]

private theorem cut_boundary [∀i,(N i).Normal] (i : I) (l r : List (Letter P)) (legal : Boundary N i (l++r)) :
    ∃h : N i,(h.val:G)=read r*read l := by
  obtain ⟨w,eq,mem⟩ := legal
  let left := w.take l.length
  let right := w.drop l.length
  have lr : left++right=w := List.take_append_drop .. 
  have leq : l=left.map (Letter.peripheral i) := by
    have h := congrArg (List.take l.length) eq
    simpa [left] using h
  have req : r=right.map (Letter.peripheral i) := by
    have h := congrArg (List.drop l.length) eq
    simpa [right] using h
  have total : left.prod * right.prod ∈ N i := by simpa [←List.prod_append,lr] using mem
  let h := right.prod*left.prod
  have belongs : h∈N i := by
    have conj := Subgroup.Normal.conj_mem (inferInstance : (N i).Normal) _ total left.prod⁻¹
    simpa [h,mul_assoc] using conj
  exact ⟨⟨h,belongs⟩,by rw [leq,req,read_peripheral,read_peripheral]; rfl⟩

theorem extract [∀i,(N i).Normal] (s : Ported P) (x : G) (ok : s.tape.Good N) :
    ∃ fs : List (Hole P N), (fs.map Hole.tag)=s.ports x ∧ fs.length=s.tape.holes ∧
      product fs*(x*read s.tape.outer) = x*s.tape.walk := by
  induction s generalizing x with
  | nil => exact ⟨[],rfl,rfl,by simp [tape,Tape.walk,Tape.outer]⟩
  | write a r ih =>
    obtain ⟨fs,tag,len,eq⟩ := ih (x*a.value) ok
    exact ⟨fs,tag,len,by simpa [tape,Tape.walk,Tape.outer,mul_assoc] using eq⟩
  | graft t i l r s il ir is_ =>
    obtain ⟨inner,bound,rest⟩ := ok
    obtain ⟨gl,gr⟩ := Tape.good_join _ _ |>.mp inner
    rw [Tape.outer_join] at bound
    let y := x*t*l.tape.walk
    let z := y*r.tape.walk*t⁻¹
    obtain ⟨ls,tl,nl,eqL⟩ := il (x*t) gl
    obtain ⟨rs,tr,nr,eqR⟩ := ir y gr
    obtain ⟨ss,ts,ns,eqS⟩ := is_ z rest
    obtain ⟨h,entry⟩ := cut_boundary i l.tape.outer r.tape.outer bound
    let a : Hole P N := ⟨i,y,h⟩
    refine ⟨ss++rs++a::ls,by simp [ports,ts,tr,tl,a,y,z,Hole.tag],?_,?_⟩
    · simp [tape,Tape.holes,Tape.holes_join,nl,nr,ns]; omega
    · simp only [product_append,product_cons]
      change product ss * product rs * (a.effect * product ls) * (x*read s.tape.outer) =
        x*((t*(l.tape.join r.tape).walk*t⁻¹)*s.tape.walk)
      have S : product ss=z*s.tape.walk*(read s.tape.outer)⁻¹*z⁻¹ := by
        rw [←eqS]; group
      have R : product rs=y*r.tape.walk*(read r.tape.outer)⁻¹*y⁻¹ := by
        rw [←eqR]; group
      have L : product ls=x*t*l.tape.walk*(read l.tape.outer)⁻¹*(x*t)⁻¹ := by
        rw [←eqL]; group
      simp only [S,R,L,a,Hole.effect,entry,Tape.walk_join,z,y]
      group

end Ported
#print axioms Ported.extract
end WellNestedWordProblem.CubicalGeometry.Depth.FillingWords

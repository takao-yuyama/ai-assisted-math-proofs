import WellNestedWordProblem.CubicalGeometry.FillingDiagrams
import WellNestedWordProblem.CubicalGeometry.FillingDetachPorts

/-! Least hole number is inherited at every component of a cut tree.
The boundary word of a hole may change inside its normal kernel
when the developed product of the attached component is preserved. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
variable {G I : Type} [Group G] {P : I → Subgroup G} {N : (i : I) → Subgroup (P i)}

def Tight (N : (i : I) → Subgroup (P i)) (s : Tape P) : Prop :=
  ∀ z : Tape P, z.Good N → z.outer=s.outer → z.walk=s.walk → s.holes≤z.holes

def TightFrame (N : (i : I) → Subgroup (P i)) (i : I) (s : Tape P) : Prop :=
  ∀ z : Tape P, z.Good N → Boundary N i z.outer → z.walk=s.walk → s.holes≤z.holes

def Tape.reduced (N : (i : I) → Subgroup (P i)) : Tape P → Prop
  | .nil => True
  | .write _ r => r.reduced N
  | .graft _ i b r => read b.outer≠1 ∧ TightFrame N i b ∧ b.reduced N ∧ r.reduced N

theorem Tight.reduced (s : Tape P) (ok : s.Good N) (least_ : Tight N s) : s.reduced N := by
  induction s with
  | nil => trivial
  | write a s ih =>
    apply ih ok
    intro z good out walk
    exact least_ (.write a z) good (congrArg (a::·) out) (congrArg (a.value*·) walk)
  | graft g i b r ib ir =>
    obtain ⟨gb,bound,gr⟩ := ok
    have frame : TightFrame N i b := by
      intro z good eligible val
      have n := least_ (.graft g i z r) ⟨good,eligible,gr⟩ rfl (by simp [Tape.walk,val])
      simp only [Tape.holes] at n; omega
    refine ⟨?_,frame,ib gb (fun z good out => frame z good (out ▸ bound)),?_⟩
    · intro trivial_
      obtain ⟨out,walk,legal,size⟩ := Tape.detach_data (N:=N) g b
      have smaller := least_ ((b.detach g).join r) ((Tape.good_join _ _).mpr ⟨legal.mpr gb,gr⟩)
        (by simp [out,Tape.outer]) (by simp [walk,trivial_,Tape.walk])
      simp only [Tape.holes_join,Tape.holes,size] at smaller; omega
    · apply ir gr
      intro z good out walk
      have n := least_ (.graft g i b z) ⟨gb,bound,good⟩ out (by simp [Tape.walk,walk])
      simp only [Tape.holes] at n; omega

theorem LeastDiagram.reduced {d : G → Nat} {w : List (Letter P)} {s : Tape P} (best : LeastDiagram N d w s) :
    s.reduced N := Tight.reduced s best.typed (fun z good out walk =>
      best.leastHoles z ⟨out.trans best.outside,walk.trans best.closed,good⟩)

def PeripherallyExact (P : I → Subgroup G) (N : (i : I) → Subgroup (P i)) (q : Nat) :=
  ∀i, ∀p : P i, ∀f : List (Hole P N), f.length≤q → product f=p.val → p∈N i

/-- If separate boundary positions of one hole return to the same
coset, the intervening part contains no cut to a child hole. -/
theorem TightFrame.no_child_return [∀i,(N i).Normal] {i : I} (l b r : Tape P)
    (frame : Boundary N i (l.join (b.join r)).outer) (good : (l.join (b.join r)).Good N)
    (min_ : TightFrame N i (l.join (b.join r))) (inside : b.walk∈P i)
    (known : PeripherallyExact P N b.holes) : b.holes=0 := by
  obtain ⟨gl,gr⟩ := (Tape.good_join _ _).mp good
  obtain ⟨gb,gr'⟩ := (Tape.good_join _ _).mp gr
  simp only [Tape.outer_join] at frame
  obtain ⟨A,Z,la,bcr,total⟩ := frame.split
  let B := Z.take b.outer.length
  let R := Z.drop b.outer.length
  have br : B++R=Z := List.take_append_drop ..
  have lb : b.outer=B.map (Letter.peripheral i) := by
    simpa [B] using congrArg (List.take b.outer.length) bcr
  have lr : r.outer=R.map (Letter.peripheral i) := by
    simpa [R] using congrArg (List.drop b.outer.length) bcr
  have eval (w : List (P i)) : read (w.map (Letter.peripheral i))=(w.prod:G) := by
    induction w with
    | nil => simp [read]
    | cons _ _ ih => simp [Letter.value,ih]
  let v : P i := ⟨b.walk,inside⟩
  obtain ⟨fs,_,size,ord⟩ := Ported.extract (Ported.standard b) 1 (by simpa using gb)
  simp only [Ported.tape_standard,one_mul] at size ord
  have ker : v*B.prod⁻¹∈N i := by
    apply known i _ fs size.le
    change product fs=b.walk*(B.prod:G)⁻¹
    rw [←ord,lb,eval]; group
  have rot := Subgroup.Normal.conj_mem (inferInstance : (N i).Normal) _ ker A.prod
  have newmem : A.prod*v*R.prod∈N i := by
    have old : A.prod*(B.prod*R.prod)∈N i := by simpa [←List.prod_append,br] using total
    simpa [mul_assoc] using (N i).mul_mem rot old
  let short := l.join (.write (.peripheral i v) r)
  have eligible : Boundary N i short.outer :=
    ⟨A++v::R,by simp [short,Tape.outer,la,lr],by simpa [mul_assoc] using newmem⟩
  have less := min_ short ((Tape.good_join _ _).mpr ⟨gl,gr'⟩) eligible
    (by simp [short,Tape.walk,Letter.value,v,mul_assoc])
  simp only [short,Tape.holes_join,Tape.holes] at less
  omega

#print axioms TightFrame.no_child_return
end WellNestedWordProblem.CubicalGeometry.Depth.FillingWords

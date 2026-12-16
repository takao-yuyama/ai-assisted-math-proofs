import WellNestedWordProblem.CubicalGeometry.FillingMergePorts

/-! Exposing one peripheral edge on a cut as the boundary of a dummy
hole. Its two boundary letters are inverse, it carries the original
subdiagram, and the total length of cuts strictly decreases. The
dummy port may be put on either lift of the cut. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth.FillingWords.Ported
variable {G I : Type} [Group G] {P : I → Subgroup G} {N : (i : I) → Subgroup (P i)}

structure Exposure [DecidableEq (Coset P)] (N : (i : I) → Subgroup (P i)) (d : G → Nat) (x : G)
    (u : Coset P) (s t : Ported P) : Prop where
  outer : t.tape.outer=s.tape.outer
  walk : t.tape.walk=s.tape.walk
  legal : s.tape.Good N → t.tape.Good N
  count : t.tape.holes=s.tape.holes+1
  cuts : t.tape.cost d<s.tape.cost d
  ports : (t.ports x).count u=(s.ports x).count u+1

private theorem dummy (j : I) (h : P j) : Boundary N j [.peripheral j h,.peripheral j h⁻¹] :=
  ⟨[h,h⁻¹],rfl,by simp⟩

theorem expose_forward [DecidableEq (Coset P)] (d : G → Nat) (x a b : G) (j : I) (h : P j)
    (cheap : d a+d b<d (a*(h:G)*b)) (i : I) (l r s : Ported P) :
    ∃ t, Exposure N d x (representative P j (x*a)) (.graft (a*(h:G)*b) i l r s) t := by
  let h1 := Letter.peripheral j h
  let h2 := Letter.peripheral j h⁻¹
  let t : Ported P := .graft a j .nil (.write h1 (.graft b i l r (.write h2 .nil))) s
  refine ⟨t,rfl,?_,?_,?_,?_,?_⟩
  · simp [t,tape,Tape.walk,Letter.value,h1,h2,mul_assoc]
  · rintro ⟨inner,old,rest⟩
    exact ⟨⟨inner,old,trivial⟩,by simpa [tape,Tape.outer,Tape.join,h1,h2] using dummy (N:=N) j h,rest⟩
  · simp [t,tape,Tape.holes]; omega
  · simp [t,tape,Tape.cost]; omega
  · simp [t,ports,h1,h2,tape,Tape.walk,Letter.value,mul_assoc,List.count_append,List.count_cons]
    split <;> omega

theorem expose_backward [DecidableEq (Coset P)] (d : G → Nat) (x a b : G) (j : I) (h : P j)
    (cheap : d a+d b<d (a*(h:G)*b)) (i : I) (l r s : Ported P) :
    ∃ t, Exposure N d x (representative P j (x*(a*(h:G)*b)*(l.tape.walk*r.tape.walk)*b⁻¹))
       (.graft (a*(h:G)*b) i l r s) t := by
  let h1 := Letter.peripheral j h
  let h2 := Letter.peripheral j h⁻¹
  let t : Ported P := .graft a j (.write h1 (.graft b i l r .nil)) (.write h2 .nil) s
  refine ⟨t,rfl,?_,?_,?_,?_,?_⟩
  · simp [t,tape,Tape.walk,Letter.value,h1,h2,mul_assoc]
  · rintro ⟨inner,old,rest⟩
    refine ⟨(Tape.good_join _ _).mpr ⟨⟨inner,old,trivial⟩,trivial⟩,?_,rest⟩
    simpa [tape,Tape.outer,Tape.join,h1,h2] using dummy (N:=N) j h
  · simp [t,tape,Tape.holes]; omega
  · simp [t,tape,Tape.cost]; omega
  · simp [t,ports,h1,h2,tape,Tape.walk,Letter.value,mul_assoc,List.count_append,List.count_cons]
    split <;> omega

#print axioms expose_forward
#print axioms expose_backward
end WellNestedWordProblem.CubicalGeometry.Depth.FillingWords.Ported

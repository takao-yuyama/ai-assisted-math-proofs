import WellNestedWordProblem.CubicalGeometry.FillingPorts

/-! Existence of least-type punctured diagrams and the factorization
obstruction for distinct holes with prescribed ports. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
variable {G I : Type} [Group G] {P : I → Subgroup G} {N : (i : I) → Subgroup (P i)}

structure Diagram (N : (i : I) → Subgroup (P i)) (w : List (Letter P)) (t : Tape P) : Prop where
  outside : t.outer=w
  closed : t.walk=1
  typed : t.Good N

structure LeastDiagram (N : (i : I) → Subgroup (P i)) (d : G → Nat) (w : List (Letter P)) (t : Tape P) : Prop
    extends Diagram N w t where
  leastHoles : ∀z, Diagram N w z → t.holes≤z.holes
  leastCuts : ∀z, Diagram N w z → z.holes=t.holes → t.cost d≤z.cost d

theorem star_diagram (s : List (Hole P N)) (w : List (Letter P)) (eq : product s*read w=1) :
    Diagram N w ((Tape.star s).join (Tape.text w)) ∧ ((Tape.star s).join (Tape.text w)).holes=s.length := by
  obtain ⟨out,prod,good,n⟩ := Tape.star_data s
  exact ⟨⟨by simp [out],by simpa [prod] using eq,by simp [good]⟩,by simp [n]⟩

theorem exists_diagram_iff [∀i,(N i).Normal] (w : List (Letter P)) :
    (∃ t, Diagram N w t) ↔ read w ∈ Subgroup.normalClosure (relations P N) := by
  constructor
  · rintro ⟨t,ok⟩
    have type_ : (Ported.standard t).tape.Good N := by simpa using ok.typed
    obtain ⟨fs,_,_,eq⟩ := Ported.extract (Ported.standard t) 1 type_
    simp only [Ported.tape_standard,one_mul,ok.outside,ok.closed] at eq
    have mem : product fs ∈ Subgroup.normalClosure (relations P N) := (in_kernel_iff _).mpr ⟨fs,rfl⟩
    have cos : read w=(product fs)⁻¹ := by rw [←mul_left_cancel_iff (a:=product fs),eq,mul_inv_cancel]
    exact cos ▸ (Subgroup.normalClosure _).inv_mem mem
  · intro inside
    obtain ⟨fs,eq⟩ := (in_kernel_iff _).mp ((Subgroup.normalClosure _).inv_mem inside)
    exact ⟨_,(star_diagram fs w (by rw [eq,inv_mul_cancel])).1⟩

theorem least_diagram [∀i,(N i).Normal] (d : G → Nat) (w : List (Letter P))
    (ker : read w ∈ Subgroup.normalClosure (relations P N)) : ∃t,LeastDiagram N d w t := by
  classical
  obtain ⟨s,sv⟩ := (exists_diagram_iff w).mpr ker
  let Q n := ∃t, Diagram N w t ∧ t.holes=n
  have q : ∃n,Q n := ⟨_,s,sv,rfl⟩
  obtain ⟨t,ok,hn⟩ := Nat.find_spec q
  let C n := ∃t, Diagram N w t ∧ t.holes=Nat.find q ∧ t.cost d=n
  have c : ∃n,C n := ⟨_,t,ok,hn,rfl⟩
  obtain ⟨t,ok,n,k⟩ := Nat.find_spec c
  refine ⟨t,ok,fun z hz => n ▸ Nat.find_min' q ⟨z,hz,rfl⟩,?_⟩
  intro z hz same
  exact k ▸ Nat.find_min' c ⟨z,hz,same.trans n,rfl⟩

theorem LeastDiagram.ports_distinct [∀i,(N i).Normal] {d : G → Nat} {w : List (Letter P)} {t : Tape P}
    (best : LeastDiagram N d w t) (s : Ported P) (eq : s.tape=t) :
    (s.ports 1).Nodup := by
  have good := (eq ▸ best.typed : s.tape.Good N)
  obtain ⟨fs,tag,count,prod⟩ := Ported.extract s 1 good
  rw [eq] at count prod
  simp only [one_mul,best.closed,best.outside] at prod
  have min_ : Minimal (product fs) fs := by
    refine ⟨rfl,?_⟩
    intro l val
    obtain ⟨diag,len⟩ := star_diagram l w (by rwa [val])
    exact count ▸ len ▸ best.leastHoles _ diag
  exact tag ▸ min_.reduced.2

#print axioms LeastDiagram.ports_distinct
#print axioms least_diagram
end WellNestedWordProblem.CubicalGeometry.Depth.FillingWords

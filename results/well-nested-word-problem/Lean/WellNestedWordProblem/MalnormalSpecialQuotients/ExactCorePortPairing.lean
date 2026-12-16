import WellNestedWordProblem.MalnormalSpecialQuotients.PartialRegularPairing
import WellNestedWordProblem.MalnormalSpecialQuotients.SubsetSeparation

/-! The selected boundary orbits of a subgroup core determine
a partial pairing of finite sheets. Exact boundary traces
prevent two lifts of a single boundary orbit from disagreeing
about which opposite sheet to pair. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

noncomputable section
variable {E P U V : Type} [Group E] [MulAction E P] [MulAction E U] [MulAction E V]
variable (left : P → U) (right : P → V)
variable (leftMoves : ∀ (g : E) x,left (g • x)=g • left x)
variable (rightMoves : ∀ (g : E) x,right (g • x)=g • right x)

include leftMoves rightMoves in
theorem exact_port_trace_reflects_equality (K : Subgroup E)
    (sameOrbit : ∀ x y : P,left x=left y → ∃ e : E,e • x=y)
    (trace : ∀ (e : E) (x : P),e • left x=left x  →
      ∃ k∈K,∃ h : E,h • x=x ∧ e=k*h)
    (trivial : ∀ (k : E),k∈K → ∀ y : V,k • y=y) :
    ∀ x y : P,left x=left y → right x=right y := by
  intro x y e
  obtain ⟨g,rfl⟩ := sameOrbit x y e
  have fixed : g • left x=left x := by rw [←leftMoves,e]
  obtain ⟨a,ha,b,hb,rfl⟩ := trace g x fixed
  rw [rightMoves,mul_smul,←rightMoves,hb,trivial a ha]

include leftMoves rightMoves in
theorem exact_port_image_pairing
    (agree : ∀ x y : P,left x=left y ↔ right x=right y) :
    ∃ f : (Set.range left)≃(Set.range right),
      (∀ x : P, f ⟨left x,⟨x,rfl⟩⟩=⟨right x,⟨x,rfl⟩⟩) ∧
      ∀ (g : E) (x : Set.range left),
        let y := f x
        ∃ z : Set.range left,z.val=g • x.val ∧ (f z).val=g • y.val := by
  classical
  let f (x : Set.range left) : Set.range right :=
    ⟨right x.property.choose,⟨x.property.choose,rfl⟩⟩
  have read (x : P) : (f ⟨left x,⟨x,rfl⟩⟩).val=right x :=
    (agree _ x).mp ((show left ((⟨left x,⟨x,rfl⟩⟩ : Set.range left).property.choose)=left x from
      (⟨left x,⟨x,rfl⟩⟩ : Set.range left).property.choose_spec))
  have injective : Function.Injective f := by
    rintro ⟨_,⟨x,rfl⟩⟩ ⟨_,⟨y,rfl⟩⟩ h
    apply Subtype.ext
    exact (agree x y).mpr ((read x).symm.trans ((congrArg Subtype.val h).trans (read y)))
  have surjective : Function.Surjective f := by
    rintro ⟨_,⟨x,rfl⟩⟩
    exact ⟨⟨left x,⟨x,rfl⟩⟩,Subtype.ext (read x)⟩
  let e := Equiv.ofBijective f ⟨injective,surjective⟩
  refine ⟨e,fun x=>Subtype.ext (read x),?_⟩
  rintro g ⟨_,⟨x,rfl⟩⟩
  refine ⟨⟨left (g • x),⟨g • x,rfl⟩⟩,leftMoves g x,?_⟩
  change (f ⟨left (g • x),⟨g • x,rfl⟩⟩).val=g • (f ⟨left x,⟨x,rfl⟩⟩).val
  rw [read,read,rightMoves]

include leftMoves rightMoves in
theorem exact_core_ports_extend [Finite U] [Finite V]
    (agree : ∀ x y : P,left x=left y ↔ right x=right y)
    (same : (MulAction.toPermHom E U).ker=(MulAction.toPermHom E V).ker)
    (freeU : ∀ (h : E) (x : U),h • x=x → (MulAction.toPerm h : Equiv.Perm U)=1)
    (freeV : ∀ (h : E) (y : V),h • y=y → (MulAction.toPerm h : Equiv.Perm V)=1)
    (degree : Nat.card U=Nat.card V) :
    ∃ f : U≃V,(∀ (g : E) x,f (g • x)=g • f x) ∧ ∀ x : P,f (left x)=right x := by
  obtain ⟨e,read,flow⟩ := exact_port_image_pairing left right leftMoves rightMoves agree
  have stable {Z : Type} [MulAction E Z] (f : P → Z) (moves : ∀ (g : E) x,f (g • x)=g • f x)
      (g : E) (z : Z) : g • z∈Set.range f  ↔  z∈Set.range f := by
    constructor
    · rintro ⟨x,hit⟩
      exact ⟨g⁻¹ • x,by rw [moves,hit,inv_smul_smul]⟩
    · rintro ⟨x,rfl⟩
      exact ⟨g • x,moves g x⟩
  have staysL := stable left leftMoves
  have staysR := stable right rightMoves
  obtain ⟨pair,all,mark⟩ := regular_actions_extend_partial_pairing
    (MulAction.toPermHom E U) (MulAction.toPermHom E V) same freeU freeV degree
    (Set.range left) (Set.range right) e staysL staysR (by
      intro h x
      obtain ⟨z,hz,hz'⟩ := flow h x
      have atZ : (⟨h • x.val,(staysL h x.val).mpr x.property⟩ : Set.range left)=z := Subtype.ext hz.symm
      exact atZ ▸ hz')
  refine ⟨pair,all,fun x=>?_⟩
  exact (mark ⟨left x,⟨x,rfl⟩⟩).trans (congrArg Subtype.val (read x))

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling.exact_core_ports_extend

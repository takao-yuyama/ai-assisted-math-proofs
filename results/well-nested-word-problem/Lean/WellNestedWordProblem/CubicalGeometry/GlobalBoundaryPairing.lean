import WellNestedWordProblem.CubicalGeometry.RegularReferencePairing
import WellNestedWordProblem.CubicalGeometry.EquivariantReferencePairing

/-! Balanced regular reference fibres can all be paired
equivariantly. The paired point is on the other side and the
extra bit is reversed. -/
namespace WellNestedWordProblem.CubicalGeometry.Gluing

open WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
noncomputable section

variable {Q X Y : Type} [Group Q] [MulAction Q X] [MulAction Q Y]

@[instance_reducible] def referenceFiberAction
    (ref : X→Y) (moves : ∀ (g : Q) x,ref (g • x)=g • ref x) (y : Y) :
    MulAction (MulAction.stabilizer Q y) {x : X // ref x=y} where
  smul g x := ⟨g.val • x.val,by
    rw [moves,x.property]
    exact g.property⟩
  one_smul x := Subtype.ext (one_smul Q x.val)
  mul_smul g h x := Subtype.ext (mul_smul g.val h.val x.val)

theorem pair_regular_boundary_fibers
    (ref : X→Y) (moves : ∀ (g : Q) x,ref (g • x)=g • ref x)
    (finite : ∀ y,Finite {x : X // ref x=y})
    (side : X→Bool) (sideMoves : ∀ (g : Q) x y,ref x=ref y →
      (side (g • x)=side (g • y) ↔ side x=side y))
    (balance : ∀ y,Nat.card {x : {x : X // ref x=y} // side x.val=false}=
      Nat.card {x : {x : X // ref x=y} // side x.val=true})
    (N : ∀ y,FiniteIndexNormalSubgroup (MulAction.stabilizer Q y))
    (regular : ∀ y (g : MulAction.stabilizer Q y) x,ref x=y → (g.val • x=x ↔ g∈(N y).toSubgroup)) :
    ∃ join : X×Bool→X×Bool,Function.Involutive join ∧
      (∀ p,ref (join p).1=ref p.1) ∧
      (∀ (g : Q) x b,join (g • x,b)=(g • (join (x,b)).1,(join (x,b)).2)) ∧
      (∀ p,side (join p).1≠side p.1) ∧ ∀ p,(join p).2= !p.2 := by
  classical
  let F (i : Orbit Q Y) := {x : X // ref x=i.out}
  let H (i : Orbit Q Y) := MulAction.stabilizer Q i.out
  let _ (i : Orbit Q Y) : MulAction (H i) (F i) := referenceFiberAction ref moves i.out
  let _ (i : Orbit Q Y) : Finite (F i) := finite i.out
  have choices (i : Orbit Q Y) :
      ∃ join : F i×Bool→F i×Bool,Function.Involutive join ∧
        (∀ (g : H i) x b,join (g • x,b)=(g • (join (x,b)).1,(join (x,b)).2)) ∧
        (∀ x b,side (join (x,b)).1.val≠side x.val) ∧ ∀ x b,(join (x,b)).2= !b := by
    refine regular_reference_pairs_after_doubling (fun x : F i=>side x.val) ?_ (balance i.out) (N i.out) ?_
    · intro g x y
      exact sideMoves g.val x.val y.val (x.property.trans y.property.symm)
    · intro g x
      refine ⟨fun eq=> (regular i.out g x.val x.property).mp ?_,fun h=>Subtype.ext ((regular i.out g x.val x.property).mpr h)⟩
      exact congrArg (fun z : F i=>z.val) eq
  choose join invol natural opposite bit using choices
  let pair (i : Orbit Q Y) (p : X×Bool) : X×Bool :=
    if atI : ref p.1=i.out then ((join i (⟨p.1,atI⟩,p.2)).1.val,(join i (⟨p.1,atI⟩,p.2)).2) else p
  have read (i : Orbit Q Y) (x : F i) (b : Bool) :
      pair i (x.val,b)=((join i (x,b)).1.val,(join i (x,b)).2) := dite_eq_left x.property
  refine equivariant_reference_pairings ref moves side sideMoves pair ?_ ?_ ?_ ?_ ?_
  · rintro i ⟨x,b⟩ atI
    let v : F i := ⟨x,atI⟩
    change ref (pair i (v.val,b)).1=i.out
    rw [read]
    exact (join i (v,b)).1.property
  · rintro i ⟨x,b⟩ atI
    let v : F i := ⟨x,atI⟩
    change pair i (pair i (v.val,b))=(v.val,b)
    rw [read]
    rw [read]
    change ((join i (join i (v,b))).1.val,(join i (join i (v,b))).2)=(v.val,b)
    rw [invol i (v,b)]
  · intro i g x b atI
    let v : F i := ⟨x,atI⟩
    change pair i ((g • v).val,b)=(g.val • (pair i (v.val,b)).1,(pair i (v.val,b)).2)
    rw [read,read,natural]
    rfl
  · rintro i ⟨x,b⟩ atI
    let v : F i := ⟨x,atI⟩
    change side (pair i (v.val,b)).1≠side v.val
    rw [read]
    exact opposite i v b
  · rintro i ⟨x,b⟩ atI
    let v : F i := ⟨x,atI⟩
    change (pair i (v.val,b)).2= !b
    rw [read]
    exact bit i v b

end
end WellNestedWordProblem.CubicalGeometry.Gluing

#print axioms WellNestedWordProblem.CubicalGeometry.Gluing.pair_regular_boundary_fibers

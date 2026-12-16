import WellNestedWordProblem.CubicalGeometry.ReversingBoundaryPairing
import WellNestedWordProblem.MalnormalSpecialQuotients.RegularSheetActions
import Mathlib.GroupTheory.FiniteIndexNormalSubgroup

/-! Pair the two sides of one reference component. The same
regular kernel is sufficient, even when some group elements
interchange its coorientations. -/
namespace WellNestedWordProblem.CubicalGeometry.Gluing

open WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
noncomputable section

variable {H X : Type} [Group H] [MulAction H X] [Finite X]

private theorem paired_fixed_sides (side : X→Bool)
    (fixed : ∀ (g : H) x,side (g • x)=side x)
    (balanced : Nat.card {x : X // side x=false}=Nat.card {x : X // side x=true})
    (free : ∀ (g h : H) (x : X),g • x=h • x → g=h) :
    ∃ swap : X→X,Function.Involutive swap ∧
      (∀ (g : H) x,swap (g • x)=g • swap x) ∧ ∀ x,side (swap x)≠side x := by
  classical
  by_cases has : Nonempty X
  · let F (b : Bool) := {x : X // side x=b}
    let _ (b : Bool) : MulAction H (F b) :=
      { smul := fun g x=>⟨g • x.val,(fixed g x.val).trans x.property⟩
        one_smul := fun x=>Subtype.ext (one_smul H x.val)
        mul_smul := fun g h x=>Subtype.ext (mul_smul g h x.val) }
    have inhabitants : ∀ b : Bool,Nonempty (F b) := by
      rcases has with ⟨x⟩
      have there : Nonempty (F (side x)) := ⟨⟨x,rfl⟩⟩
      cases h : side x
      · let _ : Nonempty (F false) := h ▸ there
        have ht : 0<Nat.card (F true) := balanced ▸ (Nat.card_pos : 0<Nat.card (F false))
        have yes : Nonempty (F true) := (Nat.card_pos_iff.mp ht).1
        intro b
        cases b
        · infer_instance
        · exact yes
      · let _ : Nonempty (F true) := h ▸ there
        have hf : 0<Nat.card (F false) := balanced.symm ▸ (Nat.card_pos : 0<Nat.card (F true))
        have yes : Nonempty (F false) := (Nat.card_pos_iff.mp hf).1
        intro b
        cases b
        · exact yes
        · infer_instance
    let ρ (b : Bool) := MulAction.toPermHom H (F b)
    have regular (b : Bool) (g : H) (x : F b) (loop : ρ b g x=x) : g=1 :=
      free g 1 x.val ((congrArg Subtype.val loop).trans (one_smul H x.val).symm)
    have kernel (b : Bool) : (ρ b).ker=⊥ := by
      let x := (inhabitants b).some
      ext g
      change ρ b g=1 ↔ g=1
      refine ⟨fun eq=>regular b g x (congrArg (fun e : Equiv.Perm (F b)=>e x) eq),fun eq=>eq ▸ (ρ b).map_one⟩
    obtain ⟨e,eq⟩ := regular_actions_intertwine (ρ false) (ρ true)
      ((kernel false).trans (kernel true).symm)
      (fun g x h=> (regular false g x h) ▸ (ρ false).map_one)
      (fun g x h=> (regular true g x h) ▸ (ρ true).map_one) balanced
    let switchSide (x : X) : X := if h : side x=false then (e ⟨x,h⟩).val else
      (e.symm ⟨x,by simpa using h⟩).val
    have left (x : F false) : switchSide x.val=(e x).val := dite_eq_left x.property
    have right (x : F true) : switchSide x.val=(e.symm x).val := dite_eq_right
      (x.property.trans_ne (show true≠false by decide))
    have goes (b : Bool) (x : F b) : side (switchSide x.val)= !b := by
      cases b
      · rw [left]
        exact (e x).property
      · rw [right]
        exact (e.symm x).property
    refine ⟨switchSide,?_ ,?_ ,?_⟩
    · intro x
      cases h : side x
      · let a : F false := ⟨x,h⟩
        change switchSide (switchSide a.val)=a.val
        rw [left,right,e.symm_apply_apply]
      · let a : F true := ⟨x,h⟩
        change switchSide (switchSide a.val)=a.val
        rw [right,left,e.apply_symm_apply]
    · intro g x
      cases h : side x
      · let a : F false := ⟨x,h⟩
        change switchSide ((ρ false g a).val)=g • switchSide a.val
        rw [left,left]
        exact congrArg Subtype.val (eq g a)
      · let a : F true := ⟨x,h⟩
        change switchSide ((ρ true g a).val)=g • switchSide a.val
        rw [right,right]
        have inv : e.symm (ρ true g a)=ρ false g (e.symm a) := by
          apply e.injective
          rw [e.apply_symm_apply,eq,e.apply_symm_apply]
        exact congrArg Subtype.val inv
    · intro x
      have h := goes (side x) ⟨x,rfl⟩
      change side (switchSide x)= !(side x) at h
      rw [h]
      cases side x <;> decide
  · exact ⟨id,fun _=>rfl,fun _ _=>rfl,fun x=>(has ⟨x⟩).elim⟩

omit [Finite X] in
private theorem bool_symmetry_reverses_everywhere (side : X→Bool) (g : H)
    (preserves : ∀ {x y : X},side (g • x)=side (g • y) ↔ side x=side y)
    (x : X) (swapped : side (g • x)≠side x) (y : X) :
    side (g • y)≠side y := by
  intro fixed
  by_cases same : side x=side y
  · exact swapped ((preserves.mpr same).trans (fixed.trans same.symm))
  · have diff : side (g • x)≠side (g • y) := fun e=>same (preserves.mp e)
    cases atX : side x <;> cases movesX : side (g • x) <;> cases atY : side y <;>
      cases movesY : side (g • y) <;> simp_all

theorem regular_reference_pairs_after_doubling
    (side : X→Bool)
    (moves : ∀ (g : H) {x y : X},side (g • x)=side (g • y) ↔ side x=side y)
    (balanced : Nat.card {x : X // side x=false}=Nat.card {x : X // side x=true})
    (N : FiniteIndexNormalSubgroup H)
    (regular : ∀ (g : H) (x : X),g • x=x ↔ g∈N.toSubgroup) :
    ∃ join : X×Bool→X×Bool,Function.Involutive join ∧
      (∀ (g : H) x b,join (g • x,b)=(g • (join (x,b)).1,(join (x,b)).2)) ∧
      (∀ x b,side (join (x,b)).1≠side x) ∧ ∀ x b,(join (x,b)).2= !b := by
  classical
  let _ := N.isNormal'
  let J := H ⧸ N.toSubgroup
  let π := QuotientGroup.mk' N.toSubgroup
  let σ := QuotientGroup.lift N.toSubgroup (MulAction.toPermHom H X) (by
    intro g member
    exact Equiv.ext (fun x=>(regular g x).mpr member))
  let _ : MulAction J X := MulAction.compHom X σ
  have lifted (g : H) (x : X) : π g • x=g • x := rfl
  have preserves (g : J) {x y : X} : side (g • x)=side (g • y) ↔ side x=side y := by
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective N.toSubgroup g
    change side (π a • x)=side (π a • y) ↔ side x=side y
    rw [lifted a x,lifted a y]
    exact moves a
  have free (g h : J) (x : X) (equal : g • x=h • x) : g=h := by
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective N.toSubgroup g
    obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective N.toSubgroup h
    change a • x=b • x at equal
    apply QuotientGroup.eq.mpr
    apply (regular (a⁻¹*b) x).mp
    rw [mul_smul,←equal,inv_smul_smul]
  have result : ∃ join : X×Bool→X×Bool,Function.Involutive join ∧
      (∀ (g : J) x b,join (g • x,b)=(g • (join (x,b)).1,(join (x,b)).2)) ∧
      (∀ x b,side (join (x,b)).1≠side x) ∧ ∀ x b,(join (x,b)).2= !b := by
    by_cases someFlip : ∃ (g : J) (x : X),side (g • x)≠side x
    · obtain ⟨g,x,opposed⟩ := someFlip
      exact reversing_boundary_pairs_after_doubling side (fun a {_ _}=>preserves a) g
        (bool_symmetry_reverses_everywhere side g (fun {u v}=>preserves g (x:=u) (y:=v)) x opposed) free
    · have fixed (g : J) (x : X) : side (g • x)=side x := by
        by_contra no
        exact someFlip ⟨g,x,no⟩
      obtain ⟨swap,invol,natural,opposed⟩ := paired_fixed_sides side fixed balanced free
      refine ⟨fun p=>(swap p.1,!p.2),?_,?_,fun x _=>opposed x,fun _ _=>rfl⟩
      · intro p
        exact Prod.ext (invol p.1) (Bool.not_not p.2)
      · intro g x b
        exact Prod.ext (natural g x) rfl
  obtain ⟨join,invol,natural,opposed,bit⟩ := result
  exact ⟨join,invol,fun g x b=>by simpa only [lifted] using natural (π g) x b,opposed,bit⟩

end
end WellNestedWordProblem.CubicalGeometry.Gluing

#print axioms WellNestedWordProblem.CubicalGeometry.Gluing.regular_reference_pairs_after_doubling

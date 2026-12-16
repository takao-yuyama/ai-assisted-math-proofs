import WellNestedWordProblem.MalnormalSpecialQuotients.VertexSheetCoordinates

/-! When a boundary symmetry swaps its two sides, a free
action on the regular boundary lifts admits an equivariant,
side-changing involution after doubling. The last bit keeps
track of whether to use the chosen swap or its inverse. -/
namespace WellNestedWordProblem.CubicalGeometry.Gluing

open WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
noncomputable section

variable {H X : Type} [Group H] [MulAction H X]

theorem reversing_boundary_pairs_after_doubling
    (side : X→Bool)
    (moves : ∀ (g : H) {x y : X},side (g • x)=side (g • y) ↔ side x=side y)
    (r : H) (reverses : ∀ x,side (r • x)≠side x)
    (free : ∀ (g h : H) (x : X),g • x=h • x → g=h) :
    ∃ join : X×Bool→X×Bool,Function.Involutive join ∧
      (∀ (g : H) x b,join (g • x,b)=(g • (join (x,b)).1,(join (x,b)).2)) ∧
      (∀ x b,side (join (x,b)).1≠side x) ∧ ∀ x b,(join (x,b)).2= !b := by
  classical
  let i : X→Orbit H X := vertexClass H
  let t : X→H := vertexTransport H
  let move (b : Bool) := if b then r⁻¹ else r
  let jump (x : X) (b : Bool) := (t x*move b) • (i x).out
  let join (p : X×Bool) := (jump p.1 p.2,!p.2)
  have transport (g : H) (x : X) : t (g • x)=g*t x := by
    apply free _ _ (i x).out
    rw [←show i (g • x)=i x from vertex_class_smul H g x]
    change vertexTransport H (g • x) • (vertexClass H (g • x)).out=
      (g*vertexTransport H x) • (vertexClass H (g • x)).out
    rw [vertex_transport_smul,mul_smul,vertex_class_smul,vertex_transport_smul]
  have same (x : X) (b : Bool) : i (jump x b)=i x := by
    change vertexClass H ((t x*move b) • (i x).out)=i x
    rw [vertex_class_smul]
    exact Quotient.out_eq (i x)
  have read (x : X) (b : Bool) : t (jump x b)=t x*move b := by
    apply free _ _ (i x).out
    calc
      t (jump x b) • (i x).out=t (jump x b) • (i (jump x b)).out :=
        congrArg (fun y : Orbit H X=>t (jump x b) • y.out) (same x b).symm
      _ = jump x b := vertex_transport_smul H _
      _ = (t x*move b) • (i x).out := rfl
  have turn (x : X) (b : Bool) : jump (jump x b) (!b)=x := by
    change (t (jump x b)*move (!b)) • (i (jump x b)).out=x
    rw [read,same,mul_assoc]
    have unit : move b*move (!b)=1 := by cases b <;> simp [move]
    rw [unit,mul_one]
    exact vertex_transport_smul H x
  refine ⟨join,?_,?_,?_,fun _ _=>rfl⟩
  · rintro ⟨x,b⟩
    exact Prod.ext (turn x b) (by simp [join])
  · intro g x b
    refine Prod.ext ?_ rfl
    change (t (g • x)*move b) • (i (g • x)).out=g • ((t x*move b) • (i x).out)
    rw [transport,show i (g • x)=i x from vertex_class_smul H g x,mul_assoc,mul_smul]
  · intro x b opp
    have sameSide : side (move b • (i x).out)=side (i x).out := (moves (t x)).mp (by
      change side ((t x*move b) • (i x).out)=side x at opp
      rw [←mul_smul,show t x • (i x).out=x from vertex_transport_smul H x]
      exact opp)
    cases b
    · exact reverses _ sameSide
    · have back := reverses (r⁻¹ • (i x).out)
      rw [smul_inv_smul] at back
      exact back sameSide.symm

end
end WellNestedWordProblem.CubicalGeometry.Gluing

#print axioms WellNestedWordProblem.CubicalGeometry.Gluing.reversing_boundary_pairs_after_doubling

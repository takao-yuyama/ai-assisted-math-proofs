import WellNestedWordProblem.MalnormalSpecialQuotients.EquivariantOrbitFiber
import WellNestedWordProblem.MalnormalSpecialQuotients.VertexSheetCoordinates

/-! Finitely many boundary orbits and finite joint stabilizers
of distinct boundaries give an almost malnormal family in
the stabilizer of the chamber. -/
namespace WellNestedWordProblem.CubicalGeometry.Gluing

open WellNestedWordProblem.MalnormalSpecialQuotients WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
noncomputable section

variable {Q X Y : Type} [Group Q] [MulAction Q X] [MulAction Q Y]

theorem orbit_representative_stabilizers_almost_malnormal (p : X→Y)
    (moves : ∀ (g : Q) x,p (g • x)=g • p x) (o : Y)
    (bank : HasOrbitBank (MulAction.stabilizer Q o) {x | p x=o})
    (joint : ∀ {x y},p x=o → p y=o → x≠y →
      Finite (MulAction.stabilizer Q x⊓MulAction.stabilizer Q y : Subgroup Q)) :
    let A := MulAction.stabilizer Q o
    ∃ (I : Type) (_ : Finite I) (rep : I→X),
      (∀ i,p (rep i)=o) ∧ (∀ x,p x=o → ∃ i,∃ a : A,a.val • rep i=x) ∧
      ∀ i j (g : A),
        let H (l : I) := (MulAction.stabilizer Q (rep l)).subgroupOf A
        Infinite (H i⊓(H j).map (MulAut.conj g).toMonoidHom : Subgroup A) → i=j ∧ g∈H i := by
  intro A
  let X₀ := {x : X // p x=o}
  let _ : MulAction A X₀ :=
    { smul := fun g x=>⟨g.val • x.val,by
        have fixed : g.val • o=o := g.property
        rw [moves,x.property,fixed]⟩
      one_smul := fun x=>Subtype.ext (one_smul Q x.val)
      mul_smul := fun g h x=>Subtype.ext (mul_smul g.val h.val x.val) }
  let I := Orbit A X₀
  let rep (i : I) := i.out.val
  obtain ⟨J,finite,u,read⟩ := bank
  let _ : Finite J := finite
  have atO (j : J) : p (u j)=o := by
    change u j∈{x | p x=o}
    rw [←read]
    exact ⟨j,(1:A),one_smul _ _⟩
  have finiteI : Finite I := by
    refine Finite.of_surjective (fun j=>vertexClass A (⟨u j,atO j⟩ : X₀)) ?_
    intro k
    obtain ⟨x,rfl⟩ := Quotient.mk_surjective k
    have hit : x.val∈orbitBank A u := read.symm ▸ x.property
    obtain ⟨j,g,eq⟩ := hit
    have align : g • (⟨u j,atO j⟩ : X₀)=x := Subtype.ext eq
    exact ⟨j,(vertex_class_smul A g _).symm.trans (congrArg (vertexClass A) align)⟩
  refine ⟨I,finiteI,rep,fun i=>i.out.property,?_,?_⟩
  · intro x atX
    let y : X₀ := ⟨x,atX⟩
    let i := vertexClass A y
    refine ⟨i,vertexTransport A y,?_⟩
    exact congrArg Subtype.val (vertex_transport_smul A y)
  · intro i j g H infinite
    have sends : p (g.val • rep j)=o := by
      have fixed : g.val • o=o := g.property
      rw [moves,show p (rep j)=o from j.out.property,fixed]
    have eq : rep i=g.val • rep j := by
      by_contra distinct
      let F := MulAction.stabilizer Q (rep i)⊓MulAction.stabilizer Q (g.val • rep j)
      let _ : Finite F := joint i.out.property sends distinct
      let into (a : (H i⊓(H j).map (MulAut.conj g).toMonoidHom : Subgroup A)) : F :=
        ⟨a.val.val,a.property.1,by
          obtain ⟨h,fix,read⟩ := a.property.2
          have readVal : a.val.val=g.val*h.val*g.val⁻¹ :=
            (congrArg (fun x : A=>x.val) read).symm
          have fixes : h.val • rep j=rep j := fix
          change a.val.val • (g.val • rep j)=g.val • rep j
          rw [readVal,mul_smul,mul_smul,inv_smul_smul,fixes]⟩
      have inj : Function.Injective into := by
        intro x y same
        apply Subtype.ext
        apply Subtype.ext
        change (into x).val=(into y).val
        exact congrArg (fun z : F=>z.val) same
      exact (not_finite_iff_infinite.mpr infinite) (Finite.of_injective into inj)
    have aligned : i.out=g • j.out := Subtype.ext eq
    have same : i=j := (Quotient.out_eq i).symm.trans
      ((congrArg (vertexClass A) aligned).trans ((vertex_class_smul A g j.out).trans (Quotient.out_eq j)))
    refine ⟨same,?_⟩
    change g.val • rep i=rep i
    rw [←same] at eq
    exact eq.symm

end
end WellNestedWordProblem.CubicalGeometry.Gluing

#print axioms WellNestedWordProblem.CubicalGeometry.Gluing.orbit_representative_stabilizers_almost_malnormal

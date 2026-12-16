import WNGraphPairNaturalStars
import WNGraphPairOrbitFibers
import Mathlib.Algebra.Group.Action.Sum
namespace WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut
open Function
variable {H U X Y I:Type} [Group H] [MulAction H U]

theorem flags_from_orbits (o:I→U) (onto:∀p:U,∃(i:I)(x:H),x•o i=p)
    (ir:IndecomposableFlags H (id:U→U)):IndecomposableFlags H o:=by
  intro L R _ _ _ _ e rel
  apply ir L R e
  intro v
  obtain ⟨i,x,rfl⟩:=onto v
  obtain ⟨k,side⟩:=rel i
  have move (D:Subgroup (Monoid.Coprod L R))
      (base:∀h∈MulAction.stabilizer H (o i),k⁻¹*e h*k∈D):
      ∀h∈MulAction.stabilizer H (id (x•o i)),(e x*k)⁻¹*e h*(e x*k)∈D:=by
    intro h stay
    change h∈MulAction.stabilizer H (x•o i) at stay
    rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj] at stay
    obtain ⟨y,hy,rfl⟩:=stay
    simpa [MulAut.conj_apply,mul_assoc] using base y hy
  exact ⟨e x*k,side.imp (move _) (move _)⟩

theorem finite_sum_orbits [MulAction H X] [MulAction H Y]
    [Finite (MulAction.orbitRel.Quotient H X)] [Finite (MulAction.orbitRel.Quotient H Y)]:
    Finite (MulAction.orbitRel.Quotient H (X⊕Y)):=by
  classical
  let S:=MulAction.orbitRel.Quotient H X⊕MulAction.orbitRel.Quotient H Y
  let proj:S→MulAction.orbitRel.Quotient H (X⊕Y):=Sum.elim (fun i=>⟦Sum.inl i.out⟧) (fun i=>⟦Sum.inr i.out⟧)
  apply Finite.of_surjective proj
  intro q
  induction q using Quotient.inductionOn with | _ x=>
    cases x with
    | inl x=>
      let i:MulAction.orbitRel.Quotient H X:=⟦x⟧
      obtain ⟨g,hg⟩:=MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact i.out_eq))
      exact ⟨Sum.inl i,Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨g,congrArg Sum.inl hg⟩))⟩
    | inr x=>
      let i:MulAction.orbitRel.Quotient H Y:=⟦x⟧
      obtain ⟨g,hg⟩:=MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact i.out_eq))
      exact ⟨Sum.inr i,Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨g,congrArg Sum.inr hg⟩))⟩

theorem natural_free_star {B E:Type} [Fintype E] [Nontrivial E] [Finite B]
    [Nonempty U] [Finite (MulAction.orbitRel.Quotient H U)] (ρ:H→*FreeGroup B) (inj:Injective ρ) (label:U→FreeGroup B)
    (fix:∀u,(MulAction.stabilizer H u).map ρ=Subgroup.zpowers (label u))
    (inf_:∀u,¬IsOfFinOrder (label u)) (basis:H≃*FreeGroup E) (ir:IndecomposableFlags H (id:U→U)):FreeStar label:=by
  classical
  let _ : Nonempty (MulAction.orbitRel.Quotient H U):=⟨⟦Classical.choice ‹Nonempty U›⟧⟩
  let _:=Fintype.ofFinite (MulAction.orbitRel.Quotient H U)
  obtain ⟨o,apart,onto⟩:=orbit_places (K:=H) (Z:=U)
  exact free_chart_of_stabilizers ρ inj label fix inf_ basis o apart onto (flags_from_orbits o onto ir)

#print axioms flags_from_orbits
#print axioms natural_free_star
end WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut

import WellNestedWordProblem.MalnormalSpecialQuotients.WordEdgeCosetGeometry

/-! Edge transporter cosets are equivariant, with a one-point
orbit bank for the stabilizer of the corresponding actual edge. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open SimpleGraph WellNestedWordProblem.Geometry WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
open WellNestedWordProblem.MalnormalSpecialQuotients
open MullerSchupp.GroupComparisons (GroupLaw)
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G V : Type} [GroupLaw G] [MulAction G V] {X : SimpleGraph V}
variable (moves : ∀ (g : G) {x y : V},X.Adj x y → X.Adj (g • x) (g • y))
variable (a : X.Dart)

theorem edge_transporters_moves (g x : G) (d : X.Dart) :
    g*x∈edgeTransporters moves a (translateTreeDart moves g d) ↔ x∈edgeTransporters moves a d := by
  change s((g*x) • a.fst,(g*x) • a.snd)=s(g • d.fst,g • d.snd) ↔ s(x • a.fst,x • a.snd)=s(d.fst,d.snd)
  simp only [mul_smul,Sym2.eq_iff,(MulAction.injective g).eq_iff]

theorem edge_transporters_has_orbit_bank (safe : WithoutInversions G X)
    (d : X.Dart) (x : G) (read : x∈edgeTransporters moves a d) :
    letI : MulAction G G := {smul := (· * ·),one_smul := one_mul,mul_smul := mul_assoc}
    HasOrbitBank (edgeGroup G d.fst d.snd) (edgeTransporters moves a d) := by
  let _ : MulAction G G := {smul := (· * ·),one_smul := one_mul,mul_smul := mul_assoc}
  have stabilizes (g : G) : translateTreeDart moves g d=d ↔ g∈edgeGroup G d.fst d.snd := by
    constructor
    · intro h
      exact ⟨congrArg (fun e : X.Dart=>e.fst) h,congrArg (fun e : X.Dart=>e.snd) h⟩
    · rintro ⟨l,r⟩
      exact Dart.ext _ _ (Prod.ext l r)
  have conjugate (y : G) (hy : y∈edgeTransporters moves a d) :
      translateTreeDart moves (y*x⁻¹) d=d := by
    let e := translateTreeDart moves (y*x⁻¹) d
    have equiv := edge_transporters_moves moves a (y*x⁻¹) x d
    rw [inv_mul_cancel_right] at equiv
    have hit := equiv.mpr read
    change (translateTreeDart moves y a).edge=e.edge at hit
    change (translateTreeDart moves y a).edge=d.edge at hy
    have unordered : e.edge=d.edge := hit.symm.trans hy
    change s((y*x⁻¹) • d.fst,(y*x⁻¹) • d.snd)=s(d.fst,d.snd) at unordered
    rcases Sym2.eq_iff.mp unordered with ⟨l,r⟩|⟨l,r⟩
    · exact Dart.ext _ _ (Prod.ext l r)
    · exact (safe _ d.adj l r).elim
  refine ⟨Unit,inferInstance,fun _=>x,?_⟩
  ext y
  constructor
  · rintro ⟨_,g,rfl⟩
    have hit := (edge_transporters_moves moves a g.val x d).mpr read
    rwa [(stabilizes _).mpr g.property] at hit
  · intro hy
    exact ⟨(),⟨y*x⁻¹,(stabilizes _).mp (conjugate y hy)⟩,inv_mul_cancel_right ..⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.edge_transporters_has_orbit_bank

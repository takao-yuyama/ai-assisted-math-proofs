import WellNestedWordProblem.MalnormalSpecialQuotients.WallCutSupportOrbits
import WellNestedWordProblem.CubicalGeometry.EquivariantWallSeeds

/-! A finite list of wall orbits turns individual quasiconvexity
of the wall stabilizers into a single bound for all seed sides. -/
namespace WellNestedWordProblem.Geometry.Walls

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G T W X : Type} [GroupLaw G] [MulAction G W] [MulAction G X] {ev : T → G}
variable (m : Marking ev) (side : W → X → Bool) (o : X)
variable (moves : ∀ (g : G) (w : W) (x : X),side (g • w) (g • x)=side w x)

include moves in
theorem all_seed_sides_quasiconvex_of_wall_stabilizers
    (reps : List W) (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
    (qc : ∀ w∈reps,∃ R,SetConvex (wordDistance m) (MulAction.stabilizer G w : Set G) R)
    (finite : ∀ x y : X,{u : W | side u x≠side u y}.Finite) :
    ∃ R,∀ U∈orbits (reps.map (pulledSide (G:=G) side o)),SetConvex (wordDistance m) U R := by
  classical
  let I := {w : W // w∈reps}
  let _ : Finite I := reps.finite_toSet.to_subtype
  let _ : Fintype I := Fintype.ofFinite I
  let read (w : W) (g : G) := side w (g • o)
  have equiv (g : G) (w : W) (x : G) : read (g • w) (g*x)=read w x := by
    change side (g • w) ((g*x) • o)=side w (x • o)
    rw [mul_smul,moves]
  have each (i : I) : ∃ R,∀ b : Bool,SetConvex (wordDistance m) {x | read i.val x=b} R := by
    obtain ⟨K,hK⟩ := qc i.val i.property
    exact halfspaces_quasiconvex_of_finite_cuts_and_quasiconvex_stabilizer m read equiv i.val C K hyp hK
      (fun g=>finite ((1 : G) • o) (g • o))
  choose R good using each
  let B := Finset.univ.sup R
  have enlarge (i : I) (b : Bool) : SetConvex (wordDistance m) {x | read i.val x=b} B := by
    intro p left right j hj
    obtain ⟨z,hz,close⟩ := good i b p left right j hj
    exact ⟨z,hz,close.trans (Finset.le_sup (f:=R) (Finset.mem_univ i))⟩
  refine ⟨B,?_⟩
  rintro U ⟨S,isSeed,g,readSide⟩
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp isSeed
  let i : I := ⟨w,hw⟩
  have image (S : Set G) : shifted g S=(g*·) '' S := by
    ext x
    constructor
    · intro hx
      exact ⟨g⁻¹*x,hx,mul_inv_cancel_left ..⟩
    · rintro ⟨y,hy,rfl⟩
      change g⁻¹*(g*y)∈S
      rwa [inv_mul_cancel_left]
  rcases readSide with forward|reverse
  · rw [forward,image]
    exact translate m _ B (enlarge i true) g
  · have reads : (pulledSide (G:=G) side o w)ᶜ={x | read w x=false} := by
      ext x
      change (¬read w x=true) ↔ read w x=false
      cases read w x <;> decide
    rw [reverse,←shifted_compl,reads,image]
    exact translate m _ B (enlarge i false) g

end
end WellNestedWordProblem.Geometry.Walls

#print axioms WellNestedWordProblem.Geometry.Walls.all_seed_sides_quasiconvex_of_wall_stabilizers

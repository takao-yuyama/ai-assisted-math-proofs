import WNQuasiconvexHeight
import Mathlib.GroupTheory.Coset.Defs

namespace WellNestedWordProblem.Geometry.Quasiconvex
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup
variable {G T I:Type} [GroupLaw G] {ev:T→G}

/-- After a single common translation, every member of the family has a
representative in the same explicit finite pool in the ordinary word metric. -/
theorem coset_representatives [Fintype I] (m:Marking ev) (C Q:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (H:I→Subgroup G) (r:I→G) (qc:∀i,IsQuasiconvex m (H i) Q)
    (large:{g:G | ∀i,(r i)⁻¹*g*r i∈H i}.Infinite) :
    ∃x:G,∀i,∃z∈MullerSchupp.Treewidth.finiteBall m 1 (Q+4*C),
      (r i:G⧸H i) = ((x*z:G):G⧸H i) := by
  obtain ⟨x,hit⟩ := coset_center m C Q hyp H r qc large
  refine ⟨x,fun i=>?_⟩
  obtain ⟨h,inside,near⟩ := hit i
  let z := x⁻¹*(r i*h)
  have loc : x*z=r i*h := by dsimp [z]; group
  refine ⟨z,MullerSchupp.Treewidth.contains_ball m 1 z _ ?_,?_⟩
  · have e := MullerSchupp.CenterGeometry.dist_translate m.norm x 1 z
    change (wordDistance m).d (x*1) (x*z)=(wordDistance m).d 1 z at e
    rw [mul_one,loc] at e
    change (wordDistance m).d 1 z ≤ Q+4*C
    rwa [←e]
  · apply QuotientGroup.eq.mpr
    rwa [loc,inv_mul_cancel_left]

/-- The height bound is independent of the choice of distinct cosets,
including the case of the empty family. -/
theorem finite_height (m:Marking ev) (C Q:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (H:Subgroup G) (qc:IsQuasiconvex m H Q) :
    ∃N:Nat,∀{I:Type} [Fintype I] (r:I→G),Function.Injective (fun i=>(r i:G⧸H)) →
      {g:G | ∀i,(r i)⁻¹*g*r i∈H}.Infinite → Fintype.card I≤N := by
  classical
  let B := (MullerSchupp.Treewidth.finiteBall m 1 (Q+4*C)).toFinset
  refine ⟨B.card,?_⟩
  intro I _ r distinct large
  obtain ⟨x,meet⟩ := coset_representatives m C Q hyp (fun _=>H) r (fun _=>qc) large
  choose z small eq using meet
  let f (i:I) : B := ⟨z i,List.mem_toFinset.mpr (small i)⟩
  have inj : Function.Injective f := by
    intro i j same
    have sameZ : z i=z j := congrArg Subtype.val same
    exact distinct ((eq i).trans (sameZ ▸ (eq j).symm))
  simpa using Fintype.card_le_of_injective f inj

end WellNestedWordProblem.Geometry.Quasiconvex
#print axioms WellNestedWordProblem.Geometry.Quasiconvex.coset_representatives
#print axioms WellNestedWordProblem.Geometry.Quasiconvex.finite_height

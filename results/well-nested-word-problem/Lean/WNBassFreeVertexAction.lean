import WNBassProduct
import Mathlib.Algebra.Group.Int.TypeTags

/-! When all vertex stabilizers in a tree action are trivial, the
Bass--Serre free product is free on the edges outside the quotient
spanning tree. The quotient can have infinitely many vertices. -/
namespace WellNestedWordProblem.BassSerre

open MullerSchupp.GroupTree Monoid
attribute [local instance] WNPlane.projectInstance

variable {G V : Type} [Group G] {t : Rooted V} {a : Action G V t}

theorem free_of_trivial_vertex_stabilizers (no : NoInversion a) (edge : EdgeFree a)
    (fixed : ∀ (g : G) (v : V), a.act g v = v → g = 1) : IsFreeGroup G := by
  let d := connectedDomain a
  let F := FreeGroup (Extra d)
  let read : ∀ i : Index d, Factor d i →* F
    | .inl _ => 1
    | .inr e => zpowersHom F (FreeGroup.of e)
  let p : Formal d →* F := CoprodI.lift read
  let q : F →* Formal d := FreeGroup.lift (fun e => edgePart d e (Multiplicative.ofAdd 1))
  have first : p.comp q = MonoidHom.id F := by
    apply FreeGroup.ext_hom
    intro e
    change p (q (FreeGroup.of e)) = FreeGroup.of e
    rw [show q (FreeGroup.of e) = edgePart d e (Multiplicative.ofAdd 1) from FreeGroup.lift_apply_of]
    change p (CoprodI.of (i := Sum.inr e) (Multiplicative.ofAdd 1)) = FreeGroup.of e
    rw [CoprodI.lift_of]
    change FreeGroup.of e ^ (1 : ℤ) = FreeGroup.of e
    exact zpow_one _
  have last : q.comp p = MonoidHom.id (Formal d) := by
    apply CoprodI.ext_hom
    intro i
    apply MonoidHom.ext
    intro x
    change q (p (CoprodI.of x)) = CoprodI.of x
    rw [CoprodI.lift_of]
    cases i with
    | inl v =>
      have xOne : x = 1 := Subtype.ext (fixed x.val (d.point v) x.property)
      rw [xOne, map_one, map_one, map_one]
    | inr e =>
      change q ((FreeGroup.of e)^x.toAdd) = edgePart d e x
      rw [map_zpow, show q (FreeGroup.of e) = edgePart d e (Multiplicative.ofAdd 1) from FreeGroup.lift_apply_of,
        ← map_zpow]
      congr 1
      rw [← Int.ofAdd_mul, one_mul]
      rfl
  have left : Function.LeftInverse p q := fun x => DFunLike.congr_fun first x
  have right : Function.RightInverse p q := fun x => DFunLike.congr_fun last x
  exact IsFreeGroup.ofMulEquiv ((MulEquiv.ofBijective q ⟨left.injective, right.surjective⟩).trans
    (decomposition d no edge))

#print axioms free_of_trivial_vertex_stabilizers

end WellNestedWordProblem.BassSerre

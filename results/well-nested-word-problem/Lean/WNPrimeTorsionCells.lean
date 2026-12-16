import WellNestedWordProblem.CubicalGeometry.WordProblemFamily
import WNFiniteTorsionClassification

/-! The prime-order input in the classification is equivalent to
detecting the locally visible elements of the marked cube stabilizers. -/

namespace WellNestedWordProblem.Classification

open WNPlane WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.Walls.CubicalCenter
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] WNPlane.projectInstance

variable {G T : Type} [Group G] {ev : T → G} {seeds : List (Set G)}

/-- Every prime-order element of a representative cell stabilizer
that survives its chosen local cover survives a finite quotient of the ambient group. -/
def DetectsCellPrimeTorsion (L : LocalFamily seeds) : Prop :=
  ∀ (i : L.cells) (a : stabilizer i.val), (orderOf a.val).Prime → a ∉ L.kernel i →
    ∃ N : FiniteIndexNormalSubgroup G, a.val ∉ N

/-- Take a cellular representative and pull its finite quotient back
along conjugation. Only the one element surviving the local cover is used. -/
theorem prime_separation_of_local_detection (m : Marking ev) (L : LocalFamily seeds)
    (detect : DetectsCellPrimeTorsion L) : PrimeTorsionSeparation m := by
  intro C _ _ y _ prime
  have live : y ≠ 1 := by
    intro trivial
    exact Nat.not_prime_one (by simpa only [trivial,orderOf_one] using prime)
  have group_eq : Electric.Combing.toGroup G = (inferInstance : Group G) := Group.ext rfl
  have torsion : (letI := Electric.Combing.toGroup G; IsOfFinOrder y) :=
    (congrArg (fun S : Group G => letI := S; IsOfFinOrder y) group_eq).mpr
      (orderOf_pos_iff.mp prime.pos)
  obtain ⟨i,x,a,read,outside⟩ := L.torsion y live torsion
  let e : G ≃* G := MulAut.conj x
  have reads : a.val = e y := read
  have aPrime : (orderOf a.val).Prime := by
    have order : orderOf (e y) = orderOf y := orderOf_injective e.toMonoidHom e.injective y
    rwa [reads,order]
  obtain ⟨N,excluded⟩ := detect i a aPrime outside
  refine ⟨N,fun hit => excluded ?_⟩
  change a.val ∈ N.toSubgroup
  rw [read]
  exact N.isNormal'.conj_mem y hit x

/-- For the wall data and a hyperbolicity constant of the marked group,
the cellular detection problem has exactly the strength needed for
the bounded-ball prime separation input. -/
theorem prime_separation_iff_local_detection (m : Marking ev) {C : ℕ}
    (hyperbolic : Rips.FourPoint (wordDistance m) C) (walls : CubicalWallData m)
    (L : LocalFamily seeds) : PrimeTorsionSeparation m ↔ DetectsCellPrimeTorsion L := by
  constructor
  · intro separate i a prime _
    have live : a.val ≠ 1 := by
      intro trivial
      exact Nat.not_prime_one (by simpa only [trivial,orderOf_one] using prime)
    exact HyperbolicTorsion.torsion_separation_of_bounded_prime_order m hyperbolic
      (separate C hyperbolic walls) a.val live (orderOf_pos_iff.mp prime.pos)
  · exact prime_separation_of_local_detection m L

end WellNestedWordProblem.Classification

#print axioms WellNestedWordProblem.Classification.prime_separation_of_local_detection
#print axioms WellNestedWordProblem.Classification.prime_separation_iff_local_detection

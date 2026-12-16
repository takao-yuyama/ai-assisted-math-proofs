import WellNestedWordProblem.MalnormalSpecialQuotients.ExtendedEdgeWallOrbits
import WellNestedWordProblem.MalnormalSpecialQuotients.UniqueOrbitRepresentatives
import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteIndexWallCoordinates
import WellNestedWordProblem.CubicalGeometry.TreeWallsFiniteStabilizers

/-! A finite orbit bank expresses a wall system as stabilizer cosets.
On a finite-index extension, proper separation is checked on the
original subgroup using finitely many translates. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.Canonical
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G W I : Type} [Group G] [MulAction G W] (rep : I→W)

def cosetWallOfOrbitBank : CosetWall (fun i=>MulAction.stabilizer G (rep i)) → W :=
  fun w=>Quotient.lift (fun g : G=>g • rep w.1) (by
    intro x y eq
    have fixed : (x⁻¹*y) • rep w.1=rep w.1 := QuotientGroup.leftRel_apply.mp eq
    rw [mul_smul] at fixed
    exact ((inv_smul_eq_iff.mp fixed)).symm) w.2

theorem coset_wall_of_orbit_bank_natural (g : G)
    (w : CosetWall (fun i=>MulAction.stabilizer G (rep i))) :
    letI := cosetWallAction (fun i=>MulAction.stabilizer G (rep i))
    cosetWallOfOrbitBank rep (g • w)=g • cosetWallOfOrbitBank rep w := by
  obtain ⟨i,w⟩ := w
  obtain ⟨h,rfl⟩ := Quotient.mk_surjective w
  exact mul_smul g h (rep i)

theorem coset_wall_of_distinct_orbit_bank_bijective
    (bank : orbitBank (⊤ : Subgroup G) rep=Set.univ)
    (distinct : ∀ i j (g : G),g • rep i=rep j → i=j) :
    Function.Bijective (cosetWallOfOrbitBank (G:=G) rep) := by
  constructor
  · rintro ⟨i,q⟩ ⟨j,r⟩ eq
    obtain ⟨g,rfl⟩ := Quotient.mk_surjective q
    obtain ⟨h,rfl⟩ := Quotient.mk_surjective r
    change g • rep i=h • rep j at eq
    have same : i=j := distinct i j (h⁻¹*g) (by rw [mul_smul,eq,inv_smul_smul])
    subst j
    apply congrArg (Sigma.mk i)
    exact QuotientGroup.eq.mpr (by change (g⁻¹*h) • rep i=rep i; rw [mul_smul,←eq,inv_smul_smul])
  · intro w
    obtain ⟨i,g,eq⟩ := bank.symm ▸ Set.mem_univ w
    exact ⟨⟨i,QuotientGroup.mk g.val⟩,eq⟩

theorem coset_wall_sign_of_orbit_bank (side : W→G→Bool)
    (natural : ∀ (g : G) w x,side (g • w) (g*x)=side w x)
    (w : CosetWall (fun i=>MulAction.stabilizer G (rep i))) (x : G) :
    letI : MulAction G G := {smul := (· * ·),one_smul := one_mul,mul_smul := mul_assoc}
    cosetWallSide (fun i=>MulAction.stabilizer G (rep i)) (fun i=>side (rep i))
      (fun i g fixed u=>by
        have eq : g • rep i=rep i := fixed
        change side (rep i) (g*u)=side (rep i) u
        simpa only [eq] using natural g (rep i) u) w x=side (cosetWallOfOrbitBank rep w) x := by
  obtain ⟨i,q⟩ := w
  obtain ⟨g,rfl⟩ := Quotient.mk_surjective q
  have hit := natural g (rep i) (g⁻¹*x)
  rw [mul_inv_cancel_left] at hit
  exact hit.symm

end

section

variable {G W : Type} [GroupLaw G] [MulAction G W] (P : Subgroup G) [P.FiniteIndex]
variable (side : W→G→Bool)

theorem finite_index_ambient_wall_separation_proper
    (natural : ∀ (g : G) w x,side (g • w) (g*x)=side w x)
    (finite : ∀ x y,(physicalSeparators side x y).Finite)
    (proper : ∀ R,{h : P | (physicalSeparators side 1 (h : G)).ncard≤R}.Finite) :
    ∀ R,{g : G | (physicalSeparators side 1 g).ncard≤R}.Finite := by
  let _ := finiteIndexLeftAction P
  let _ : MulAction G G := {smul := (· * ·),one_smul := one_mul,mul_smul := mul_assoc}
  let _ : Finite (Orbit P G) := finite_index_left_action_has_finite_orbits P
  intro R
  let T (q : Orbit P G) := (fun h : P=>h.val*q.out) ''
    {h : P | (physicalSeparators side 1 (h : G)).ncard≤R+(physicalSeparators side q.out 1).ncard}
  have each (q : Orbit P G) : (T q).Finite := (proper _).image _
  apply (Set.finite_iUnion each).subset
  intro g known
  let q := point P g
  obtain ⟨h,eq⟩ := Quotient.exact (Quotient.out_eq q).symm
  have read : h.val*q.out=g := eq
  have upper := physical_wall_triangle side finite 1 g h.val
  have endEq : (physicalSeparators side g h.val).ncard=(physicalSeparators side q.out 1).ncard := by
    have moves (a : G) (w : W) (x : G) : side (a • w) (a • x)=side w x := natural a w x
    have sameWall := physical_wall_count_translate side moves h.val q.out 1
    change (physicalSeparators side (h.val*q.out) (h.val*1)).ncard=_ at sameWall
    rwa [read,mul_one] at sameWall
  rw [endEq] at upper
  exact Set.mem_iUnion.mpr ⟨q,h,upper.trans (Nat.add_le_add_right known _),read⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.coset_wall_of_distinct_orbit_bank_bijective
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.finite_index_ambient_wall_separation_proper

import WellNestedWordProblem.CubicalGeometry.PartialChamberSheets
import WellNestedWordProblem.CubicalGeometry.FillingCubicalLoops
import WellNestedWordProblem.CubicalGeometry.SheetPathDetection
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! Square-compatible sheet transport descends through the
filling. Its restriction is checked on actual orbit loops, so
no grading on the quotient vertex graph is required. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.CubicalGeometry.SquarePaths SimpleGraph
attribute [local instance] Electric.Combing.toGroup

noncomputable section

variable {G Q A : Type} [GroupLaw G] [GroupLaw Q] [Group A] {seeds : List (Set G)}
variable (disc : Discrete seeds)
private def orbitWalkTrace {x y : Vertices seeds} :
    (principalGrading seeds).walkGraph.Walk x y→List (Vertices seeds×Vertices seeds)
  | .nil=>[]
  | .cons (u:=a) (v:=b) _ tail=>(a,b)::orbitWalkTrace tail

private theorem orbit_walk_trace_is_walk (K : Subgroup G) {x y : Vertices seeds}
    (p : (principalGrading seeds).walkGraph.Walk x y) :
    letI := vertexAction disc
    OrbitWalk (principalGrading seeds) K ⟦x⟧ ⟦y⟧ (orbitWalkTrace p) := by
  let _ := vertexAction disc
  induction p with
  | nil => exact .nil _
  | cons edge _ ih => exact .cons edge ih

private theorem free_group_value_reads_walk (f : Vertices seeds→Vertices seeds→A)
    {x y : Vertices seeds} (p : (principalGrading seeds).walkGraph.Walk x y) :
    FreeGroup.lift (fun e : Vertices seeds×Vertices seeds=>f e.1 e.2)
      ((orbitWalkTrace p).map FreeGroup.of).prod=walkProduct (principalGrading seeds) f p := by
  induction p with
  | nil => simp [orbitWalkTrace,walkProduct]
  | cons _ _ ih => simp [orbitWalkTrace,walkProduct,ih]

theorem principal_walk_exists_from_base (x : Vertices seeds) :
    (principalGrading seeds).walkGraph.Reachable ⟨principal seeds 1,.refl _⟩ x := by
  have paths (n : ℕ) : ∀ v : Vertices seeds,(principalGrading seeds).level v=n→
      (principalGrading seeds).walkGraph.Reachable ⟨principal seeds 1,.refl _⟩ v := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro v level
      by_cases zero : (principalGrading seeds).level v=0
      · obtain rfl : v=(⟨principal seeds 1,.refl _⟩ : Vertices seeds) :=
          Subtype.ext (v.property.dist_eq_zero_iff.mp zero).symm
        exact .refl _
      · obtain ⟨w,step,lower⟩ := (principalGrading seeds).down v zero
        exact (ih _ (by omega) w rfl).trans (show (principalGrading seeds).walkGraph.Adj w v from step).reachable
  exact paths _ x rfl

theorem cubical_orbit_sheet_potential
    (K : Subgroup G) (loops : CubicalOrbitLoops seeds disc K)
    (f : Vertices seeds→Vertices seeds→A) (closed : Closed (principalGrading seeds) f)
    : letI := vertexAction disc
    (∀ (k : K) {x y},(principalGrading seeds).edge x y → f (k.val • x) (k.val • y)=f x y) →
      ∀ (k : K) (x : Vertices seeds),potential (principalGrading seeds) f (k.val • x)=potential (principalGrading seeds) f x := by
  let _ := vertexAction disc
  intro natural k x
  let read := FreeGroup.lift (fun e : Vertices seeds×Vertices seeds=>f e.1 e.2)
  have kills : Subgroup.normalClosure (cellRelations seeds disc K)≤read.ker := by
    apply Subgroup.normalClosure_le_normal
    intro word h
    rcases h with ⟨u,v,e,rfl⟩|⟨a,u,v,e,rfl⟩|⟨u,v,w,z,_,a,b,uv,vz,uw,wz,rfl⟩
    · change read (letter v u*letter u v)=1
      simp only [read,letter,map_mul,FreeGroup.lift_apply_of,closed.inverse e,inv_mul_cancel]
    · change read (letter (a.val • u) (a.val • v)*(letter u v)⁻¹)=1
      simp only [read,letter,map_mul,map_inv,FreeGroup.lift_apply_of,natural a e,mul_inv_cancel]
    · change read ((letter u v*letter v z)*(letter u w*letter w z)⁻¹)=1
      simp only [read,letter,map_mul,map_inv,FreeGroup.lift_apply_of,mul_inv_eq_one]
      exact closed.square uv vz uw wz b a
  have reachable : (principalGrading seeds).walkGraph.Reachable x (k.val • x) :=
    (principal_walk_exists_from_base x).symm.trans (principal_walk_exists_from_base (k.val • x))
  let p := reachable.some
  have walk : OrbitWalk (principalGrading seeds) K ⟦x⟧ ⟦k.val • x⟧ (orbitWalkTrace p) := orbit_walk_trace_is_walk disc K p
  have orbit : (⟦k.val • x⟧ : Quotient (MulAction.orbitRel K (Vertices seeds)))=⟦x⟧ :=
    Quotient.sound ⟨k,rfl⟩
  rw [orbit] at walk
  have killed : read ((orbitWalkTrace p).map FreeGroup.of).prod=1 := kills (loops _ _ walk)
  have product := free_group_value_reads_walk f p
  change read _=walkProduct (principalGrading seeds) f p at product
  have whole : walkProduct (principalGrading seeds) f p=1 := product.symm.trans killed
  have endpoint := integrate_walk (principalGrading seeds) f closed p
  rwa [whole,mul_one,eq_comm] at endpoint

theorem orbit_sheet_representation (π : G→*Q) (sur : Function.Surjective π)
    (loops : CubicalOrbitLoops seeds disc π.ker) :
    letI := vertexAction disc
    ∀ (D : ChamberSheets (principalGrading seeds) G A), (∀ (k : π.ker) x,D.act k.val x=1) →
    ∃ σ : Q→*A,∀ g x,
      σ (π g)=potential (principalGrading seeds) D.edge (g • x)*D.act g x*(potential (principalGrading seeds) D.edge x)⁻¹ := by
  let _ := vertexAction disc
  intro D trivial
  let o : Vertices seeds := ⟨principal seeds 1,.refl _⟩
  have root (x : Vertices seeds) (h : (principalGrading seeds).level x=0) : x=o :=
    Subtype.ext (x.property.dist_eq_zero_iff.mp h).symm
  have move (g : G) {x y : Vertices seeds} (h : (principalGrading seeds).edge x y) : (principalGrading seeds).edge (g • x) (g • y) :=
    translate_edge g h
  obtain ⟨ρ,read⟩ := sheet_representation (principalGrading seeds) o root move D
  have equiv (k : π.ker) {x y} (h : (principalGrading seeds).edge x y) : D.edge (k.val • x) (k.val • y)=D.edge x y := by
    have e := D.natural k.val h
    rwa [trivial k x,trivial k y,one_mul,mul_one] at e
  have contained : π.ker≤ρ.ker := by
    intro g hg
    let k : π.ker := ⟨g,hg⟩
    have back := cubical_orbit_sheet_potential disc π.ker loops D.edge D.closed (fun k _ _ => equiv k) k o
    change potential (principalGrading seeds) D.edge (g • o)=potential (principalGrading seeds) D.edge o at back
    change ρ g=1
    rw [read g o,back,trivial k o,mul_one,mul_inv_cancel]
  let σ := π.liftOfSurjective sur ⟨ρ,contained⟩
  refine ⟨σ,fun g x=>?_⟩
  exact (show σ (π g)=ρ g from by simp [σ]).trans (read g x)

theorem prime_detected_by_orbit_sheet_path [Finite A] (π : G→*Q) (sur : Function.Surjective π)
    (loops : CubicalOrbitLoops seeds disc π.ker) :
    letI := vertexAction disc
    ∀ (D : ChamberSheets (principalGrading seeds) G A), (∀ (k : π.ker) x,D.act k.val x=1) →
    ∀ (g : G) (x : Vertices seeds) (p : (principalGrading seeds).walkGraph.Walk x (g • x)),
      walkProduct (principalGrading seeds) D.edge p*D.act g x≠1 → ∃ K : FiniteIndexNormalSubgroup Q,π g∉K := by
  let _ := vertexAction disc
  intro D trivial g x p detected
  obtain ⟨σ,read⟩ := orbit_sheet_representation disc π sur loops D trivial
  refine ⟨FiniteIndexNormalSubgroup.ofSubgroup σ.ker,?_⟩
  intro inside
  have lost : σ (π g)=1 := inside
  rw [read g x] at lost
  apply detected
  apply mul_left_cancel (a:=potential (principalGrading seeds) D.edge x)
  rw [mul_one,←mul_assoc,integrate_walk (principalGrading seeds) D.edge D.closed p]
  exact mul_inv_eq_one.mp lost

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.orbit_sheet_representation

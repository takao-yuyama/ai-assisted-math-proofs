import WellNestedWordProblem.MalnormalSpecialQuotients.CompatibleFiniteIndexCoordinates
import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteIndexCutExtension

/-! Ambient cuts from two compatible coordinate readings have the
same values on every element of the edge group. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.Canonical
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G H T : Type} [GroupLaw G] [GroupLaw H] {ev : T→G}
variable (P : Subgroup G) (f : H→*G) (K : Subgroup H) (trace : P.comap f=K)

def edgeToCoveredVertex : K→*P where
  toFun k := ⟨f k.val,by
    have belongs : k.val∈P.comap f := trace.symm ▸ k.property
    exact belongs⟩
  map_one' := Subtype.ext f.map_one
  map_mul' _ _ := Subtype.ext (f.map_mul ..)

theorem finite_index_reading_of_prescribed_edge
    (read : H→K) (natural : ∀ (h : K) x,read (h.val*x)=h*read x) (one : read 1=1) :
    ∃ ρ : G→P,(∀ (g : P) x,ρ (g.val*x)=g*ρ x) ∧
      (∀ x,ρ (f x)=edgeToCoveredVertex P f K trace (read x)) ∧ ρ 1=1 := by
  subst K
  exact finite_index_reading_agrees_on_edge P f read natural one

variable {B : Type} {gen : B→P} (m : Marking ev)

theorem cut_extension_with_prescribed_edge_reading [P.FiniteIndex]
    (n : letI := WNPlane.projectLaw P; Marking gen)
    (read : H→K) (natural : ∀ (h : K) x,read (h.val*x)=h*read x) (one : read 1=1)
    (A : Subgroup P) (side : P→Bool) (R : ℕ)
    (apart : letI := WNPlane.projectLaw P
      ∀ x y,(wordDistance n).d x y≤1 →
        ¬Walls.NearSet (wordDistance n) R x (A : Set P) →
        ¬Walls.NearSet (wordDistance n) R y (A : Set P) → side x=side y)
    (stable : ∀ g∈A,∀ x,side (g*x)=side x) :
    letI : MulAction G G := {smul := (· * ·),one_smul := one_mul,mul_smul := mul_assoc}
    ∃ (cut : G→Bool) (S : Set G),
      (∀ p : P,cut p.val=side p) ∧
      (∀ x : H,cut (f x)=side (edgeToCoveredVertex P f K trace (read x))) ∧
      HasOrbitBank (A.map P.subtype) S ∧
      (∀ h∈A.map P.subtype,∀ x,cut (h*x)=cut x) ∧
      (∀ x y,(wordDistance m).d x y≤1 → x∉S → y∉S → cut x=cut y) := by
  let _ := WNPlane.projectLaw P
  let _ := finiteIndexLeftAction P
  let _ : MulAction G G := {smul := (· * ·),one_smul := one_mul,mul_smul := mul_assoc}
  let _ : Finite (Orbit P G) := finite_index_left_action_has_finite_orbits P
  obtain ⟨ρ,move,agree,base⟩ := finite_index_reading_of_prescribed_edge P f K trace read natural one
  obtain ⟨C,eq⟩ := finite_index_coordinates_of_reading P m n ρ move base
  obtain ⟨S,bank,keep,away⟩ := finite_index_cut_support_for_coordinates P m n C A side R apart stable
  refine ⟨pulledCarrierCut C side,S,?_,?_,bank,keep,away⟩
  · intro g
    have atOne := pulled_carrier_cut_at_base_orbit C side g
    simpa only [show g • (1 : G)=g.val from mul_one _] using atOne
  · intro x
    change side (C.read (f x))=side (edgeToCoveredVertex P f K trace (read x))
    rw [eq,agree]

theorem ambient_cut_stabilizer_trace_on_edge (A : Subgroup P) (J : Subgroup K)
    (small : A.comap (edgeToCoveredVertex P f K trace)=J) :
    (A.map P.subtype).comap f=J.map K.subtype := by
  ext x
  constructor
  · rintro ⟨p,hp,eq⟩
    have hit : x∈P.comap f := by change f x∈P;rw [←eq]; exact p.property
    let k : K := ⟨x,trace ▸ hit⟩
    have kEq : p=edgeToCoveredVertex P f K trace k := Subtype.ext eq
    have inside : k∈A.comap (edgeToCoveredVertex P f K trace) := by
      change edgeToCoveredVertex P f K trace k∈A
      exact kEq ▸ hp
    exact ⟨k,small ▸ inside,rfl⟩
  · rintro ⟨k,hk,rfl⟩
    have lift : k∈A.comap (edgeToCoveredVertex P f K trace) := small.symm ▸ hk
    exact ⟨edgeToCoveredVertex P f K trace k,lift,rfl⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.cut_extension_with_prescribed_edge_reading
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.ambient_cut_stabilizer_trace_on_edge

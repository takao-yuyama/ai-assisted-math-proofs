import WNSimultaneousOrder
import Mathlib.GroupTheory.OrderOfElement

/-! Simultaneous infinite values for a group-valued family and a
second family with abelian target. The second family can consist of
rational characters. -/
namespace WNPlane.MapDirections
open WellNestedWordProblem.SimultaneousOrder
open MullerSchupp.ParentCosets (Related)
attribute [local instance] WNPlane.projectInstance
variable {F G H A I J : Type} [Group F] [Group G] [Group H]

theorem commutative_powers (A : Type) [CommGroup A] : DifferentPowers A := by
  intro a b _ _ apart
  refine ⟨1,fun l n hl hn fin => ?_⟩
  obtain ⟨r,hr,one⟩ := fin.exists_pow_eq_one
  rw [mul_pow,←pow_mul,←pow_mul] at one
  apply apart ⟨l*r,n*r,Nat.mul_pos hl hr,Nat.mul_pos hn hr,Or.inr ?_⟩
  rw [natPow_project,natPow_project]
  exact eq_inv_of_mul_eq_one_left one

theorem two_targets (dg : DifferentPowers G) (dh : DifferentPowers H) (f : I→F→*G) (q : J→F→*H)
    (S : Finset I) (T : Finset J) (hw : ∀i∈S,∃x,¬IsOfFinOrder (f i x))
    (hq : ∀j∈T,∃x,¬IsOfFinOrder (q j x)) :
    ∃x,(∀i∈S,¬IsOfFinOrder (f i x)) ∧ ∀j∈T,¬IsOfFinOrder (q j x) := by
  obtain ⟨x,hx⟩ := simultaneous dg f S hw
  obtain ⟨y,hy⟩ := simultaneous dh q T hq
  obtain ⟨a,A,ha,good⟩ := combine dg f S x y (fun i hi => Or.inl (hx _ hi))
  obtain ⟨b,B,hb,right⟩ := combine dh q T x y (fun j hj => Or.inr (hy _ hj))
  let n := max A B+1
  have first := good b n hb (by dsimp [n]; omega)
  have second := right a n ha (by dsimp [n]; omega)
  exact ⟨_,first,by simpa only [Nat.mul_comm b a] using second⟩

theorem rational_start (dg : DifferentPowers G) (f : I→F→*G) (q : J→F→*Multiplicative ℚ)
    (S : Finset I) (T : Finset J) (hw : ∀i∈S,∃x,¬IsOfFinOrder (f i x))
    (hq : ∀j∈T,∃x,(q j x).toAdd≠0) :
    ∃x,(∀i∈S,¬IsOfFinOrder (f i x)) ∧ ∀j∈T,(q j x).toAdd≠0 := by
  have eq (z : Multiplicative ℚ) : IsOfFinOrder z ↔ z.toAdd=0 := isOfFinOrder_iff_eq_one _
  simpa only [eq] using two_targets dg (commutative_powers (Multiplicative ℚ)) f q S T hw
    (fun j hj => by obtain ⟨x,hx⟩ := hq j hj; exact ⟨x,fun t => hx ((eq _).mp t)⟩)

#print axioms rational_start
end WNPlane.MapDirections

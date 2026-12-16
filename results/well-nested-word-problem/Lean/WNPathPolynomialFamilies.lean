import WNPathGapAction

/-! Finite expressions with constants are exactly the subgroup generated
by constant functions and the coordinate projections. The expression for
each edge label is uniform in the variable tuples at its two vertices. -/
namespace WellNestedWordProblem.PathCoefficients.Families
open WellNestedWordProblem.PathShape WellNestedWordProblem.PathEquations
variable {H J G I K : Type} [Group G]

def algebra (X : J→H→G) : Subgroup (H→G) :=
  Subgroup.closure (Set.range X ∪ Set.range (fun c : G => fun _ : H => c))

theorem constant (X : J→H→G) (c : G) : (fun _ : H => c)∈algebra X :=
  Subgroup.subset_closure (Or.inr ⟨c,rfl⟩)

theorem variable_mem (X : J→H→G) (j : J) : X j∈algebra X :=
  Subgroup.subset_closure (Or.inl ⟨j,rfl⟩)

theorem eval_mem (X : J→H→G) {Y : K→H→G} (inY : ∀k,Y k∈algebra X) (p : Expr G K) :
    (fun h => p.eval (fun k => Y k h))∈algebra X := by
  induction p with
  | var k => exact inY k
  | const c => exact constant X c
  | mul p q ih jh => exact (algebra X).mul_mem ih jh
  | inv p ih => exact (algebra X).inv_mem ih

theorem mem_iff_expression (X : J→H→G) (f : H→G) : f∈algebra X ↔
    ∃p : Expr G J,∀h,f h=p.eval (fun j => X j h) := by
  constructor
  · intro member
    induction member using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with ⟨j,rfl⟩|⟨c,rfl⟩
      · exact ⟨.var j,fun _ => rfl⟩
      · exact ⟨.const c,fun _ => rfl⟩
    | one => exact ⟨.const 1,fun _ => rfl⟩
    | mul _ _ _ _ ih jh =>
      obtain ⟨p,hp⟩ := ih; obtain ⟨q,hq⟩ := jh
      exact ⟨.mul p q,fun h => congrArg₂ (·*·) (hp h) (hq h)⟩
    | inv _ _ ih =>
      obtain ⟨p,hp⟩ := ih
      exact ⟨.inv p,fun h => congrArg Inv.inv (hp h)⟩
  · rintro ⟨p,hp⟩
    rw [funext hp]
    exact eval_mem X (variable_mem X) p

def labelAlgebra (X : J→H→G) (K : Type) : Subgroup (H→K→G×G) where
  carrier := {u | ∀ k,(fun h => (u h k).1)∈algebra X ∧ (fun h => (u h k).2)∈algebra X}
  one_mem' := fun _ => ⟨(algebra X).one_mem,(algebra X).one_mem⟩
  mul_mem' := fun ha hb k => ⟨(algebra X).mul_mem (ha k).1 (hb k).1,(algebra X).mul_mem (ha k).2 (hb k).2⟩
  inv_mem' := fun ha k => ⟨(algebra X).inv_mem (ha k).1,(algebra X).inv_mem (ha k).2⟩

theorem edges {s : Shape I} (idem : s*s=s) (X : J→H→G) (a : H→Gaps s.slots→G) (beta : H→I→G)
    (ha : ∀ k,(fun h => a h k)∈algebra X) (hb : ∀ i,(fun h => beta h i)∈algebra X) :
    (fun h => labelEval (a h) (beta h) (labelPolys idem))∈labelAlgebra X (Gaps s.slots) := by
  let Y (j : Gaps s.slots⊕I) (h : H) := Sum.elim (a h) (beta h) j
  have mem (j) : Y j∈algebra X := by cases j with | inl k => exact ha k | inr i => exact hb i
  exact fun k => ⟨eval_mem X mem (labelPolys idem k).1,eval_mem X mem (labelPolys idem k).2⟩

theorem action (X : J→H→G) (u : H→K→G×G) (x : H→K→G)
    (hu : u∈labelAlgebra X K) (hx : ∀k,(fun h => x h k)∈algebra X) (k : K) :
    (fun h => WellNestedWordProblem.InverseLoops.act (u h) (x h) k)∈algebra X :=
  (algebra X).mul_mem ((algebra X).mul_mem (hu k).1 (hx k)) ((algebra X).inv_mem (hu k).2)

#print axioms mem_iff_expression
#print axioms edges
end WellNestedWordProblem.PathCoefficients.Families

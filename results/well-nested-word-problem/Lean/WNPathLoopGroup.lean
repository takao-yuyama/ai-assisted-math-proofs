import WNPathInterpolation
import WNPlaneCyclic
import Mathlib.GroupTheory.Finiteness

/-! In the finite complete graph on reference substitutions, loops of at
most three edges generate every loop label at the given base vertex. -/
namespace WellNestedWordProblem.PathInterpolation
attribute [local instance] WNPlane.projectInstance
variable {G V : Type} [Group G]

def loopGroup (edge : V→V→G) (a : V) : Subgroup G where
  carrier := LoopMember edge a
  one_mem' := .unit
  mul_mem' := LoopMember.mul
  inv_mem' := LoopMember.inv

theorem loop_fg [Finite V] (edge : V→V→G) (a : V) : (loopGroup edge a).FG := by
  classical
  let small : Unit⊕(V⊕(V×V))→G := Sum.elim (fun _ => edge a a)
    (Sum.elim (fun v => edge a v * edge v a) (fun vw => edge a vw.1 * edge vw.1 vw.2 * edge vw.2 a))
  let J := Subgroup.closure (Set.range small)
  have short (i) : small i∈J := Subgroup.subset_closure ⟨i,rfl⟩
  have returnPath (v : V) (p : List V) : edge a v * route edge v a p∈J := by
    induction p generalizing v with
    | nil => exact short (.inr (.inl v))
    | cons w p ih =>
      have three := short (.inr (.inr (v,w)))
      have two := short (.inr (.inl w))
      have h := J.mul_mem (J.mul_mem three (J.inv_mem two)) (ih w)
      change edge a v*(edge v w*route edge w a p)∈J
      simpa [small,mul_assoc] using h
  have eq : loopGroup edge a=J := by
    apply le_antisymm
    · intro x hx
      change LoopMember edge a x at hx
      induction hx with
      | unit => exact J.one_mem
      | loop via =>
        cases via with
        | nil => exact short (.inl ())
        | cons v p => exact returnPath v p
      | mul _ _ ih jh => exact J.mul_mem ih jh
      | inv _ ih => exact J.inv_mem ih
    · apply (Subgroup.closure_le _).mpr
      rintro _ ⟨i,rfl⟩
      rcases i with i|v|⟨v,w⟩
      · exact LoopMember.loop []
      · exact LoopMember.loop [v]
      · change LoopMember edge a (edge a v*edge v w*edge w a)
        rw [mul_assoc]; exact LoopMember.loop [v,w]
  rw [eq]
  exact ⟨(Set.finite_range small).toFinset,by simp [J]⟩

#print axioms loop_fg
end WellNestedWordProblem.PathInterpolation

import WNPathShape
import WNFactorizationForest

/-! Composition of indexed slot substitutions keeps the two endpoints.
An incompatible product is zero. The factorization-forest bound consequently
applies to actual sequences of edges of a finite substitution graph. -/
namespace WellNestedWordProblem.PathShape
inductive Arrow (V S : Type)
  | identity
  | zero
  | edge (src dst : V) (shape : S)
  deriving DecidableEq

namespace Arrow
variable {V S : Type} [DecidableEq V] [Monoid S]

def compose : Arrow V S→Arrow V S→Arrow V S
  | .identity, b => b
  | a, .identity => a
  | .zero, _ | _, .zero => .zero
  | .edge u v s, .edge x y t => if v=x then .edge u y (s*t) else .zero

instance instMonoid : Monoid (Arrow V S) where
  one := .identity
  mul := compose
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  mul_assoc a b c := by
    change compose (compose a b) c=compose a (compose b c)
    cases a <;> cases b <;> cases c <;> simp [compose] <;> split_ifs <;> simp_all [mul_assoc]

instance instFinite [Finite V] [Finite S] : Finite (Arrow V S) := by
  let code : Arrow V S→Option (Option (V×V×S))
    | .identity => none
    | .zero => some none
    | .edge u v s => some (some (u,v,s))
  exact Finite.of_injective code (by rintro (a|a|⟨u,v,s⟩) (b|b|⟨x,y,t⟩) h <;> simp_all [code])

theorem edge_product (u v w : V) (s t : S) :
    (edge u v s)*(edge v w t)=edge u w (s*t) := by change (if v=v then _ else _) = _; simp

end Arrow
open WellNestedWordProblem.Factorization

variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq V]

theorem edge_forest (I V : Type) [Fintype I] [Fintype V] [DecidableEq V] :
    ∃ h : ℕ, ∀ (vertex : ℕ→V) (shape : ℕ→Shape I) (l r : ℕ), l<r →
      Fits (fun i j => j=i+1) (wordValue (fun i => Arrow.edge (vertex i) (vertex (i+1)) (shape i))) h l r := by
  classical
  let _ := Fintype.ofFinite (Arrow V (Shape I))
  exact ⟨_,fun _ _ l r lt => factorization_forest _ l r lt⟩

omit [Fintype I] [Fintype V] in
theorem path_value (vertex : ℕ→V) (shape : ℕ→Shape I) (l n : ℕ) :
    letters (fun i => Arrow.edge (vertex i) (vertex (i+1)) (shape i)) l (n+1) =
      Arrow.edge (vertex l) (vertex (l+(n+1))) (letters shape l (n+1)) := by
  induction n with
  | zero => simp [letters]
  | succ n ih =>
    change _ * Arrow.edge (vertex (l+(n+1))) (vertex (l+(n+1)+1)) (shape (l+(n+1))) = _
    rw [ih,Arrow.edge_product]
    rfl

#print axioms edge_forest
#print axioms path_value
end WellNestedWordProblem.PathShape

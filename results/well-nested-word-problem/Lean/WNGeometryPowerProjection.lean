import CyclicWeightCoordinates
import PathGrowth

/-! Detection of the exponent in one cyclic direction. A word is reduced by
adding adjacent exponents in the same direction and deleting zero exponents.
The numerical projection and every equal-power evaluation are preserved. -/
namespace WellNestedWordProblem.Geometry.Powers
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CyclicWeightCoordinates (zpow zpow_add)
variable {G I : Type} [GroupLaw G]
local infixl:70 " ⋆ " => GroupLaw.mul
local notation "𝟙" => GroupLaw.one

abbrev Syllable (I : Type) := I × Int

def eval (g : I → G) (n : Nat) : List (Syllable I) → G
  | [] => 𝟙
  | (i,z)::xs => zpow (g i) (z*(n:Int)) ⋆ eval g n xs

def projection [DecidableEq I] (j : I) : List (Syllable I) → Int
  | [] => 0
  | (i,z)::xs => (if i=j then z else 0) + projection j xs

def Reduced : List (Syllable I) → Prop
  | [] => True
  | (i,z)::xs => z≠0 ∧ (∀ a, xs.head?=some a → i≠a.1) ∧ Reduced xs

def push [DecidableEq I] (s : Syllable I) (xs : List (Syllable I)) : List (Syllable I) :=
  if s.2=0 then xs else match xs with
    | [] => [s]
    | t::ts => if s.1=t.1 then
        if s.2+t.2=0 then ts else (s.1,s.2+t.2)::ts
      else s::t::ts

theorem reduced_push [DecidableEq I] (s : Syllable I) {xs : List (Syllable I)}
    (h : Reduced xs) : Reduced (push s xs) := by
  obtain ⟨i,z⟩ := s
  by_cases zero : z=0
  · simpa [push,zero] using h
  cases xs with
  | nil => simp [push,zero,Reduced]
  | cons t ts =>
    obtain ⟨j,w⟩ := t
    change w≠0 ∧ _ ∧ Reduced ts at h
    by_cases same : i=j
    · subst j
      by_cases cancel : z+w=0
      · simpa [push,zero,cancel] using h.2.2
      · simpa [push,zero,cancel,Reduced] using And.intro h.2.1 h.2.2
    · simpa [push,zero,same,Reduced] using And.intro same h

theorem eval_push [DecidableEq I] (g : I → G) (n : Nat) (s : Syllable I)
    (xs : List (Syllable I)) : eval g n (push s xs)=eval g n (s::xs) := by
  obtain ⟨i,z⟩ := s
  by_cases zero : z=0
  · simp [push,eval,zero]
  cases xs with
  | nil => simp [push,zero]
  | cons t ts =>
    obtain ⟨j,w⟩ := t
    by_cases same : i=j
    · subst j
      by_cases cancel : z+w=0 <;>
        simp only [push,zero,ite_false,ite_true,cancel,eval,←GroupLaw.assoc,←zpow_add,←Int.add_mul] <;>
        simp
    · simp [push,zero,same]

theorem projection_push [DecidableEq I] (j : I) (s : Syllable I) (xs : List (Syllable I)) :
    projection j (push s xs)=projection j (s::xs) := by
  obtain ⟨i,z⟩ := s
  by_cases zero : z=0
  · simp [push,projection,zero]
  cases xs with
  | nil => simp [push,zero]
  | cons t ts =>
    obtain ⟨h,w⟩ := t
    by_cases same : i=h
    · subst h
      by_cases cancel : z+w=0 <;> by_cases target : i=j <;>
        simp [push,zero,cancel,target,projection] <;> omega
    · simp [push,zero,same]

def normal [DecidableEq I] : List (Syllable I) → List (Syllable I)
  | [] => []
  | x::xs => push x (normal xs)

theorem normal_reduced [DecidableEq I] (xs : List (Syllable I)) : Reduced (normal xs) := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact reduced_push _ ih

theorem normal_eval [DecidableEq I] (g : I → G) (t : Nat) (xs : List (Syllable I)) :
    eval g t (normal xs)=eval g t xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [normal,eval_push,eval,ih]

theorem normal_projection [DecidableEq I] (j : I) (xs : List (Syllable I)) :
    projection j (normal xs)=projection j xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [normal,projection_push,projection,ih]

/-- The equal-power special case of the distinct-direction large powers
theorem; this states an identity directly on concrete group elements. -/
def BigPowers (g : I → G) : Prop :=
  ∀ xs : List (Syllable I), Reduced xs → xs≠[] → ∃ n : Nat, eval g n xs≠𝟙

theorem projection_zero [DecidableEq I] {g : I→G} (big : BigPowers g) (j : I) (xs : List (Syllable I))
    (ident : ∀ n, eval g n xs=𝟙) : projection j xs=0 := by
  by_cases empty : normal xs=[]
  · rw [←normal_projection j xs,empty]; rfl
  · obtain ⟨n,hn⟩ := big (normal xs) (normal_reduced xs) empty
    exact False.elim (hn ((normal_eval g n xs).trans (ident n)))

#print axioms projection_zero
end WellNestedWordProblem.Geometry.Powers

import WNExchangeAllProducts
import WNExchangeRadius
import WNExchangeQuadratic

/-! With the original blocks fixed, each transported change depends on its
own donor alone. It remains an exact-length product of independent factors,
with the same maximum-atom bound on each factor. -/
namespace WellNestedWordProblem.Exchange.Donors
open WellNestedWordProblem.Exchange.Mixed WellNestedWordProblem.Exchange.AllProducts WellNestedWordProblem.Exchange.Atoms WellNestedWordProblem.Exchange.Box WellNestedWordProblem.Exchange.Radius
variable {X T G : Type} [Group G]

def atBase (f : X→G) : G → List X → List (X→G)
  | _,[] => []
  | p,a::as => (fun x => conjugate p (f x*(f a)⁻¹)) :: atBase f (p*f a) as

def applyEach : List (X→G) → List X → List G
  | _,[] | [],_ => []
  | f::fs,x::xs => f x :: applyEach fs xs

theorem independent_changes (f : X→G) (p : G) (base donor : List X) :
    alternatives f p (base.zip donor) = applyEach (atBase f p base) donor := by
  induction base generalizing p donor with
  | nil => cases donor <;> rfl
  | cons a bs ih => cases donor with
    | nil => rfl
    | cons b ds => simpa [alternatives,atBase,applyEach] using ih (p*f a) ds

def suffix (b : G) : List (X→G) → List (X→G)
  | [] => []
  | [f] => [fun x => f x*b]
  | f::g::fs => f::suffix b (g::fs)

def ends (a b : G) (fs : List (X→G)) := match suffix b fs with
  | [] => []
  | f::ys => (fun x => a*f x)::ys

theorem size_suffix (b : G) (fs : List (X→G)) : (suffix b fs).length=fs.length := by
  induction fs with
  | nil => rfl
  | cons f fs ih => cases fs with
    | nil => rfl
    | cons g gs => exact congrArg (·+1) ih

theorem size_ends (a b : G) (fs : List (X→G)) : (ends a b fs).length=fs.length := by
  have sz := size_suffix b fs
  cases eq : suffix b fs <;> simpa [ends,eq] using sz

theorem suffix_prod (b : G) (fs : List (X→G)) (xs : List X) (size : fs.length=xs.length) (ne : fs ≠ []) :
    (applyEach (suffix b fs) xs).prod = (applyEach fs xs).prod * b := by
  induction fs generalizing xs with
  | nil => contradiction
  | cons f fs ih =>
    cases xs with
    | nil => simp at size
    | cons x xs =>
      cases fs with
      | nil => cases xs with | nil => simp [suffix,applyEach] | cons => simp at size
      | cons g gs => simpa [suffix,applyEach,mul_assoc] using congrArg (fun z => f x*z) (ih xs (by simpa using size) (by simp))

theorem ends_prod (a b : G) (fs : List (X→G)) (xs : List X) (size : fs.length=xs.length) (ne : fs ≠ []) :
    (applyEach (ends a b fs) xs).prod = a*(applyEach fs xs).prod*b := by
  have eq := suffix_prod b fs xs size ne
  cases h : suffix b fs with
  | nil => have := size_suffix b fs; simp [h] at this; exact False.elim (ne (List.eq_nil_of_length_eq_zero this.symm))
  | cons g gs => cases xs with
    | nil => simp_all
    | cons x xs => rw [h] at eq; simpa [ends,h,applyEach,mul_assoc] using congrArg (a*·) eq

theorem translate_atom [Fintype X] (p : Law X) (f : X→G) (a b : G) (δ : ℝ)
    (small : ∀ g, mass p f g≤δ) : ∀ g, mass p (fun x => a * f x * b) g≤δ := by
  classical
  intro g
  have eq (x : X) : a*f x*b=g ↔ f x=a⁻¹*g*b⁻¹ := by
    constructor
    · intro h; rw [←h]; group
    · intro h; rw [h]; group
  simpa only [mass,chance,eq] using small (a⁻¹*g*b⁻¹)

private theorem suffix_rel (b : G) (fs : List (X→G)) :
    List.Forall₂ (fun f g => g=f ∨ g=(fun x => f x*b)) fs (suffix b fs) := by
  induction fs with
  | nil => exact .nil
  | cons f fs ih => cases fs with
    | nil => exact .cons (Or.inr rfl) .nil
    | cons g gs => exact .cons (Or.inl rfl) ih

theorem translations (a b : G) (fs : List (X→G)) :
    List.Forall₂ (fun f g => ∃ l r, (l=1 ∨ l=a) ∧ (r=1 ∨ r=b) ∧ ∀ x, g x=l*f x*r) fs (ends a b fs) := by
  let R (f g : X→G) := ∃ l r, (l=1 ∨ l=a) ∧ (r=1 ∨ r=b) ∧ ∀ x, g x=l*f x*r
  have base (f g : X→G) (d : g=f ∨ g=fun x => f x*b) : R f g := by
    rcases d with rfl|rfl
    · exact ⟨1,1,Or.inl rfl,Or.inl rfl,by simp⟩
    · exact ⟨1,b,Or.inl rfl,Or.inr rfl,by simp⟩
  have rel := suffix_rel b fs
  cases h : suffix b fs with
  | nil => rw [h] at rel; cases rel; exact .nil
  | cons g gs =>
    rw [h] at rel
    cases rel with
    | cons head rest =>
      simp only [ends,h]
      apply List.Forall₂.cons _ (rest.imp (fun _ _ d => base _ _ d))
      rcases head with rfl|rfl
      · exact ⟨a,1,Or.inr rfl,Or.inl rfl,by simp⟩
      · exact ⟨a,b,Or.inr rfl,Or.inr rfl,by simp [mul_assoc]⟩

theorem donor_laws [Fintype X] (laws : List (Law X)) (fs : List (X→G)) (a b : G) (δ : ℝ)
    (old : List.Forall₂ (fun w f => ∀ g, mass w f g≤δ) laws fs) :
    List.Forall₂ (fun w f => ∀ g, mass w f g≤δ) laws (ends a b fs) := by
  have moved := translations a b fs
  generalize ep : ends a b fs = gs at moved ⊢
  clear ep
  induction old generalizing gs with
  | nil => cases moved; exact .nil
  | cons small tail ih =>
    cases moved with
    | cons head rest =>
      obtain ⟨l,r,_,_,eq⟩ := head
      exact .cons (by simpa only [funext eq] using translate_atom _ _ l r δ small) (ih _ rest)

theorem transported (p base : G) (fs : List (X→G)) (xs : List X) (size : fs.length=xs.length) (ne : fs≠[]) :
    (applyEach (ends p (base⁻¹*p⁻¹) fs) xs).prod = conjugate p ((applyEach fs xs).prod*base⁻¹) := by
  rw [ends_prod _ _ _ _ size ne]; simp [conjugate,mul_assoc]

#print axioms transported
#print axioms independent_changes
end WellNestedWordProblem.Exchange.Donors

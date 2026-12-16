import FreeWordProblem
import PathGrowth

/-! A concrete test group for the universal property of free generators.
Signed generators act by pushing and cancelling on the set of reduced words. -/
namespace MullerSchupp.FreeBasisTest
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.FreeWordProblem MullerSchupp.GrammarDifferences
local infixl:70 " ⋆ " => GroupLaw.mul
local prefix:max "ι" => GroupLaw.inv
local notation "𝟙" => GroupLaw.one
variable {B G : Type} [GroupLaw G]

@[simp] theorem flip_twice (s : Signed B) : MullerSchupp.FreeWordProblem.flip (MullerSchupp.FreeWordProblem.flip s)=s := by
  obtain ⟨s,b⟩ := s; cases b <;> rfl

theorem reduced_empty : Reduced ([] : List (Signed B)) := by
  rintro ⟨u,a,v,h⟩
  have := congrArg List.length h
  simp at this

theorem reduced_cons (a : Signed B) (w : List (Signed B)) : Reduced (a::w) ↔
    Reduced w ∧ ∀ t : List (Signed B), w≠MullerSchupp.FreeWordProblem.flip a :: t := by
  constructor
  · intro red
    refine ⟨?_,?_⟩
    · rintro ⟨u,b,v,rfl⟩; exact red ⟨a::u,b,v,rfl⟩
    · rintro t rfl; exact red ⟨[],a,t,rfl⟩
  · rintro ⟨tail,first⟩ ⟨p,b,v,eq⟩
    cases p with
    | nil =>
      have same := List.cons.inj eq
      exact first v (same.1 ▸ same.2)
    | cons c cs =>
      exact tail ⟨cs,b,v,(List.cons.inj eq).2⟩

abbrev Stack (B : Type) := {w : List (Signed B) // Reduced w}

noncomputable def rawPush (a : Signed B) (w : List (Signed B)) : List (Signed B) := by
  classical
  exact match w with
    | [] => [a]
    | b::t => if b=MullerSchupp.FreeWordProblem.flip a then t else a::b::t

theorem raw_reduced (a : Signed B) (w : List (Signed B)) (red : Reduced w) : Reduced (rawPush a w) := by
  classical
  cases w with
  | nil => exact (reduced_cons a []).mpr ⟨reduced_empty,by simp⟩
  | cons b t =>
    by_cases canc : b=MullerSchupp.FreeWordProblem.flip a
    · simpa only [rawPush,ite_eq_left canc] using ((reduced_cons b t).mp red).1
    · simpa only [rawPush,ite_eq_right canc] using (reduced_cons a (b::t)).mpr
        ⟨red,fun _ e => canc (List.cons.inj e).1⟩

noncomputable def push (a : Signed B) (w : Stack B) : Stack B := ⟨rawPush a w.val,raw_reduced a w.val w.property⟩

theorem push_inverse (a : Signed B) (w : Stack B) : push (MullerSchupp.FreeWordProblem.flip a) (push a w)=w := by
  classical
  apply Subtype.ext
  obtain ⟨w,red⟩ := w
  cases w with
  | nil => simp [push,rawPush]
  | cons b tail =>
    by_cases eq : b=MullerSchupp.FreeWordProblem.flip a
    · subst b
      have notAdj := ((reduced_cons (MullerSchupp.FreeWordProblem.flip a) tail).mp red).2
      cases tail with
      | nil => simp [push,rawPush]
      | cons c cs =>
        have ne : c≠a := by intro h; exact notAdj cs (by simp [h])
        simp [push,rawPush,ne]
    · simp [push,rawPush,eq]

structure Perm (X : Type) where
  f : X → X
  back : X → X
  left : ∀ x, back (f x)=x
  right : ∀ x, f (back x)=x

@[ext] theorem Perm.ext {X : Type} {p q : Perm X} (h : ∀ x, p.f x=q.f x) : p=q := by
  have fEq := funext h
  have bEq : p.back=q.back := by
    funext x
    have eq := p.left (q.back x)
    rwa [fEq,q.right] at eq
  cases p; cases q; cases fEq; cases bEq; rfl

instance instGroupLawPerm {X : Type} : GroupLaw (Perm X) where
  one := ⟨id,id,fun _ => rfl,fun _ => rfl⟩
  mul p q := ⟨p.f ∘ q.f,q.back ∘ p.back,fun x => by simp [p.left,q.left],
    fun x => by simp [p.right,q.right]⟩
  inv p := ⟨p.back,p.f,p.right,p.left⟩
  assoc _ _ _ := Perm.ext (fun _ => rfl)
  one_mul _ := Perm.ext (fun _ => rfl)
  mul_one _ := Perm.ext (fun _ => rfl)
  inv_mul p := Perm.ext p.left
  mul_inv p := Perm.ext p.right

noncomputable def generator (b : B) : Perm (Stack B) :=
  ⟨push (b,false),push (b,true),push_inverse (b,false),push_inverse (b,true)⟩

theorem letter_apply (a : Signed B) (w : Stack B) : (letter generator a).f w=push a w := by
  obtain ⟨b,s⟩ := a; cases s <;> rfl

def emptyStack (B : Type) : Stack B := ⟨[],reduced_empty⟩

theorem normal_test (w : List (Signed B)) (red : Reduced w) :
    ((read (letter generator) w).f (emptyStack B)).val = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨rt,first⟩ := (reduced_cons _ _).mp red
    change ((letter generator a).f ((read (letter generator) w).f (emptyStack B))).val=_
    rw [letter_apply,show (read (letter generator) w).f (emptyStack B)=⟨w,rt⟩ from Subtype.ext (ih rt)]
    cases w with
    | nil => rfl
    | cons b t =>
      have no : b≠MullerSchupp.FreeWordProblem.flip a := by intro h; exact first t (by simp [h])
      simp [push,rawPush,no]

theorem test_free : FreeOn (generator (B := B)) := by
  intro w red unit
  have eq := normal_test w red
  rw [unit] at eq
  exact eq.symm

theorem free_of_universal (gen : B → G)
    (universal : ∀ (Z : Type) [GroupLaw Z] (assign : B → Z), ∃ φ : G → Z,
      φ 𝟙=𝟙 ∧ (∀ x y, φ (x⋆y)=φ x⋆φ y) ∧ ∀ b, φ (gen b)=assign b) : FreeOn gen := by
  obtain ⟨φ,unit,mul,images⟩ := universal (Perm (Stack B)) generator
  have inv (g : G) : φ (ι g)=ι (φ g) := by
    apply MullerSchupp.PathGrowth.inv_unique
    rw [← mul,GroupLaw.mul_inv,unit]
  have each (x : Signed B) : φ (letter gen x)=letter generator x := by
    obtain ⟨b,s⟩ := x; cases s <;> simp [letter,images,inv]
  have transport (w : List (Signed B)) : φ (read (letter gen) w)=read (letter generator) w := by
    induction w with
    | nil => exact unit
    | cons a w ih => simp only [MullerSchupp.GrammarDifferences.read,mul,each,ih]
  intro w red identity
  apply test_free w red
  rw [← transport,identity,unit]

end MullerSchupp.FreeBasisTest

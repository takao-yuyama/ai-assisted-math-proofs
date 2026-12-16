import WNGeometryPowerProjection
import WNGeometrySemilinear

/-! Properness of the relative metric from semilinearity of the admissible
exponent itineraries and the equal-power separation theorem. The forbidden
edges carry the distinguished peripheral tag, and the test uses the actual
starting point of each edge. -/
namespace WellNestedWordProblem.Geometry.Relative
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.PathGrowth (conj)
open MullerSchupp.CyclicWeightCoordinates (zpow zpow_add)
open WellNestedWordProblem.Geometry.Powers WellNestedWordProblem.Geometry.Semilinear
variable {G J I C : Type} [GroupLaw G]
local infixl:70 " ⋆ " => GroupLaw.mul
local prefix:max "ι" => GroupLaw.inv
local notation "𝟙" => GroupLaw.one
attribute [local simp] MullerSchupp.PathGrowth.inv_left MullerSchupp.PathGrowth.inv_left' MullerSchupp.PathGrowth.inv_invol MullerSchupp.PathGrowth.inv_product

def sign (flip : Bool) (z : Int) : Int := if flip then -z else z

private theorem sign_add (f : Bool) (x y : Int) : sign f (x+y)=sign f x + sign f y := by
  cases f <;> simp [sign] <;> omega

private theorem sign_mul (f : Bool) (x y : Int) : sign f (x*y)=sign f x*y := by
  cases f <;> simp [sign,Int.neg_mul]

private theorem sign_ne (f : Bool) {x : Int} (h : x≠0) : sign f x≠0 := by
  cases f <;> simp [sign,h]

/-- Distinct indices select nonconjugate peripheral directions.  Each
direction carries a chosen normal cyclic subgroup. Conjugating a chosen
generator transports it to the corresponding generator up to inversion. -/
structure Axes (G J I : Type) [GroupLaw G] where
  gen : I → G
  base : J → I
  atPoint : G → J → I
  flip : G → J → Bool
  atUnit : ∀ j, atPoint 𝟙 j=base j
  separate : ∀ x i j, atPoint x j=base i → j=i
  transport : ∀ x j z, conj x (zpow (gen (base j)) z) =
    zpow (gen (atPoint x j)) (sign (flip x j) z)

def Peripheral (A : Axes G J I) (j : J) (x : G) : Prop := A.atPoint x j = A.base j

inductive Step (G J : Type)
  | ordinary (c : G)
  | peripheral (tag : J) (flip : Bool) (rightRep : G)

def label (A : Axes G J I) : Step G J → Nat → G
  | .ordinary c, _ => c
  | .peripheral j f r, n => zpow (A.gen (A.base j)) (sign f n) ⋆ r

def finish (A : Axes G J I) (v : Vector C) (x : G) : List (C × Step G J) → G
  | [] => x
  | (i,s)::ss => finish A v (x ⋆ label A s (v i)) ss

def allowed (A : Axes G J I) (j : J) (v : Vector C) (x : G) : List (C × Step G J) → Prop
  | [] => True
  | (i,s)::ss => (match s with | .ordinary _ => True | .peripheral k _ _ => k=j → ¬Peripheral A j x) ∧
      allowed A j v (x ⋆ label A s (v i)) ss

def delta (A : Axes G J I) (x : G) (e : Nat) : Step G J → List (Syllable I)
  | .ordinary _ => []
  | .peripheral j f _ => [(A.atPoint x j, sign (A.flip x j) (sign f (e:Int)))]

def changes (A : Axes G J I) (b e : Vector C) (x : G) : List (C × Step G J) → List (Syllable I)
  | [] => []
  | (i,s)::ss => delta A x (e i) s ++ changes A b e (x ⋆ label A s (b i)) ss

private theorem eval_append (g : I → G) (t : Nat) (xs ys : List (Syllable I)) :
    eval g t (xs++ys)=eval g t xs ⋆ eval g t ys := by
  induction xs with
  | nil => simp [eval]
  | cons x xs ih => simp [eval,ih,GroupLaw.assoc]

private theorem delta_value (A : Axes G J I) (s : Step G J) (x : G) (b e t : Nat) :
    eval A.gen t (delta A x e s)=conj x (label A s (b+e*t) ⋆ ι(label A s b)) := by
  cases s with
  | ordinary c => simp [label,delta,eval,conj]
  | peripheral j f r =>
    simp only [delta,eval,GroupLaw.mul_one,label,Int.natCast_add,Int.natCast_mul,sign_add,sign_mul]
    rw [Int.add_comm (sign f (b:Int)),zpow_add]
    simp only [MullerSchupp.PathGrowth.inv_product,GroupLaw.assoc,MullerSchupp.PathGrowth.inv_left',GroupLaw.mul_inv,GroupLaw.mul_one]
    rw [A.transport,sign_mul]

theorem ray_finish (A : Axes G J I) (b e : Vector C) (t : Nat) (p : List (C × Step G J))
    (x y : G) : finish A (ray b e t) y p =
      y ⋆ (ι x ⋆ (eval A.gen t (changes A b e x p) ⋆ finish A b x p)) := by
  induction p generalizing x y with
  | nil => simp [finish,changes,eval]
  | cons u p ih =>
    obtain ⟨c,s⟩ := u
    simp only [finish,changes,eval_append]
    rw [ih (x ⋆ label A s (b c)) _,delta_value A s x (b c) (e c) t]
    simp [ray,conj,GroupLaw.assoc]

private theorem projection_append [DecidableEq I] (j : I) (xs ys : List (Syllable I)) :
    projection j (xs++ys)=projection j xs + projection j ys := by
  induction xs with
  | nil => simp [projection]
  | cons x xs ih => simp [projection,ih,Int.add_assoc]

private theorem allowed_zero [DecidableEq I] (A : Axes G J I) (j : J) (b e : Vector C)
    (x : G) (p : List (C × Step G J)) (ok : allowed A j b x p) :
    projection (A.base j) (changes A b e x p)=0 := by
  induction p generalizing x with
  | nil => rfl
  | cons u p ih =>
    obtain ⟨c,s⟩ := u
    rw [changes,projection_append,ih _ ok.2,Int.add_zero]
    cases s with
    | ordinary c => rfl
    | peripheral k f r =>
      have away : A.atPoint x k ≠ A.base j := by
        intro eq
        have kj := A.separate _ _ _ eq
        subst k
        exact ok.1 rfl eq
      simp [delta,projection,away]

def admissible (A : Axes G J I) (j : J) (f : Bool) (r : G) (h : C)
    (p : List (C × Step G J)) (v : Vector C) : Prop :=
  let edge := label A (.peripheral j f r) (v h)
  finish A v edge p=𝟙 ∧ allowed A j v edge p

/-- On every fixed admissible closed itinerary, the exponent of its initial
peripheral edge is bounded, with no bound on subsequent exponents. -/
theorem bounded_first (A : Axes G J I) (j : J) (f : Bool) (r : G) (h : C)
    (p : List (C × Step G J)) (big : BigPowers A.gen)
    (sl : Semilinear.Set (admissible A j f r h p)) :
    ∃ M, ∀ v, admissible A j f r h p v → v h≤M := by
  classical
  apply bounded_coordinate sl h
  intro b e pos sol
  let head := Step.peripheral j f r
  let itinerary := (h,head)::p
  have closed (t : Nat) : finish A (ray b e t) 𝟙 itinerary = 𝟙 := by
    simpa [itinerary,head,finish] using (sol t).1
  have start : ray b e 0=b := by funext i; simp [ray]
  have baseok := sol 0
  rw [start] at baseok
  have baseline := closed 0
  rw [start] at baseline
  have identities (t : Nat) : eval A.gen t (changes A b e 𝟙 itinerary) = 𝟙 := by
    have eq := (ray_finish A b e t itinerary 𝟙 𝟙).symm.trans (closed t)
    simpa [baseline] using eq
  have proj := projection_zero big (A.base j) _ identities
  have none := allowed_zero A j b e (label A head (b h)) p baseok.2
  simp only [itinerary,changes,GroupLaw.one_mul,projection_append,none,Int.add_zero] at proj
  have nonzero := sign_ne (A.flip 𝟙 j) (sign_ne f (show (e h:Int)≠0 by omega))
  exact nonzero (by simpa [head,delta,projection,A.atUnit] using proj)

#print axioms bounded_first
end WellNestedWordProblem.Geometry.Relative

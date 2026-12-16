import WNExchangeNormalizedReduction
import WNExchangePaddedModel
import WNExchangeOriginalSwitches

/-! A linear radius bound for every coefficient in the new comparison
chain, including those between equal signs. All estimates are uniform over
the outside sampling space. -/
namespace WellNestedWordProblem.Exchange.ChainRadius
open WellNestedWordProblem.Exchange.Mixed WellNestedWordProblem.Exchange.Runs WellNestedWordProblem.Exchange.Chain WellNestedWordProblem.Exchange.ChainShift WellNestedWordProblem.Exchange.NormalizedReduction
open WellNestedWordProblem.Exchange.Switches WellNestedWordProblem.Exchange.Radius
variable {G T H : Type} [Group G] {e : T→G}

def Uniform (e : T→G) (n : Nat) (f : H→G) := ∀s, Radius e n (f s)
def All (e : T→G) (n : Nat) : Chain (H→G)→Prop
  | .end_ _ => True
  | .step _ c t => Uniform e n c ∧ All e n t

theorem unit (e : T→G) : Uniform e 0 (1 : H→G) := fun _ => Radius.one e
theorem mul {f g : H→G} {a b : Nat} (F : Uniform e a f) (J : Uniform e b g) : Uniform e (a+b) (f*g) := fun s => (F s).mul (J s)
theorem inv {f : H→G} {a : Nat} (F : Uniform e a f) : Uniform e a f⁻¹ := fun s => (F s).inv
theorem mono {f : H→G} {a b : Nat} (F : Uniform e a f) (h : a≤b) : Uniform e b f := fun s => (F s).mono h
theorem leftBound {f g : H→G} {a : Nat} (b : Bool) (F : Uniform e a f) (J : Uniform e a g) : Uniform e a (leftPart b f g) := by
  cases b <;> first | exact F | exact inv J
theorem rightBound {f g : H→G} {a : Nat} (b : Bool) (F : Uniform e a f) (J : Uniform e a g) : Uniform e a (rightPart b f g) := by
  cases b <;> first | exact J | exact inv F

theorem all_mono {t : Chain (H→G)} {a b : Nat} (h : All e a t) (le : a≤b) : All e b t := by
  induction t with
  | end_ => trivial
  | step _ c t ih => exact ⟨mono h.1 le,ih h.2⟩

theorem all_glue {t s : Chain (H→G)} {a : Nat} {c : H→G} (ht : All e a t) (hc : Uniform e a c) (hs : All e a s) :
    All e a (glue t c s) := by
  induction t with
  | end_ => exact ⟨hc,hs⟩
  | step _ _ _ ih => exact ⟨ht.1,ih ht.2⟩

theorem all_inv {t : Chain (H→G)} {a : Nat} (ht : All e a t) : All e a (invert t) := by
  induction t with
  | end_ => trivial
  | step b c t ih => exact all_glue (ih ht.2) (inv ht.1) (s:=.end_ (!b)) trivial

theorem all_moved {t : Chain (H→G)} {n m : Nat} {a b : H→G} (A : Uniform e n a) (B : Uniform e n b) (ht : All e m t) :
    All e (n+m+n) (moved a b t).body := by
  induction t with
  | end_ => trivial
  | step s c t ih =>
    refine ⟨?_,ih ht.2⟩
    rw [left]
    exact mul (mul (rightBound s A B) ht.1) (leftBound _ A B)

theorem constants_bound {n : Nat} {u h v : H→G} (U : Uniform e n u) (F : Uniform e n h) (V : Uniform e n v)
    (xs : List (Letter (H→G))) (good : ∀ z∈xs,Uniform e n z.1) :
    Uniform e (xs.length*(5*n)) (constants u h v xs) := by
  induction xs with
  | nil => simpa [constants] using unit (H:=H) e
  | cons z xs ih =>
    have Z := good z (by simp)
    have s : Uniform e (n+n+n) (signed z.2 (u*h*v)) := by cases z.2 <;> first | exact mul (mul U F) V | exact inv (mul (mul U F) V)
    have sum := mul (mul (mul Z s) (inv Z)) (ih (fun a hu => good a (by simp [hu])))
    have width : (n+(n+n+n)+n)+xs.length*(5*n)=(z::xs).length*(5*n) := by simp; ring
    rw [width] at sum
    simpa [constants,conjugate] using sum

theorem local_connector {n d : Nat} {u h v c c' : H→G} (U : Uniform e n u) (F : Uniform e n h) (V : Uniform e n v)
    (C : Uniform e n c) (C' : Uniform e n c') (xs : List (Letter (H→G))) (good : ∀z∈xs,Uniform e n z.1)
    (len : xs.length≤d) (b b' : Bool) :
    Uniform e ((5*d+4)*n) (connector u h v c c' b b' xs) := by
  have K := mono (constants_bound U F V xs good) (Nat.mul_le_mul_right _ len)
  apply mono (mul (mul (mul (mul (rightBound _ U V) (inv C)) K) C') (leftBound _ U V))
  exact Nat.le_of_eq (by ring)

theorem local_central {n d : Nat} {u h v c : H→G} (U : Uniform e n u) (F : Uniform e n h) (V : Uniform e n v)
    (C : Uniform e n c) (xs : List (Letter (H→G))) (good : ∀z∈xs,Uniform e n z.1) (len : xs.length≤d) (b : Bool) :
    Uniform e ((5*d+4)*n) (central h u v c b xs) := by
  have K := mono (constants_bound U F V xs good) (Nat.mul_le_mul_right _ len)
  apply mono (mul (mul (mul V K) C) (leftBound _ U V))
  nlinarith

def pieces (e : T→G) (d n : Nat) (p : Pick (H→G)) :=
  Uniform e n p.1.1 ∧ p.2.length≤d ∧ ∀z∈p.2,Uniform e n z.1

theorem branch_coefficients {n d : Nat} {u h v : H→G} (U : Uniform e n u) (F : Uniform e n h) (V : Uniform e n v)
    (q : Pick (H→G)) (ps : List (Pick (H→G))) (rh : pieces e d n q) (rp : ∀t∈ps,pieces e d n t) :
    All e ((5*d+4)*n) (body u h v q ps) := by
  induction ps generalizing q with
  | nil => trivial
  | cons t ts ih =>
    have rt := rp t (by simp)
    exact ⟨local_connector U F V rh.1 rt.1 q.2 rh.2.2 rh.2.1 _ _,ih t rt (fun z hz => rp z (by simp [hz]))⟩

theorem computed_bound {n d : Nat} {a b u v u' v' h : H→G} (A : Uniform e n a) (B : Uniform e n b)
    (U : Uniform e n u) (V : Uniform e n v) (U' : Uniform e n u') (V' : Uniform e n v') (F : Uniform e n h)
    (pre : List (Letter (H→G))) (p : Pick (H→G)) (ps : List (Pick (H→G))) (len : pre.length≤d)
    (rg : ∀z∈pre,Uniform e n z.1) (rh : pieces e d n p) (rp : ∀t∈ps,pieces e d n t) :
    All e ((10*d+10)*n) (computed a b h u v u' v' pre p ps) := by
  let w := (5*d+4)*n
  have L := local_central U F V rh.1 pre rg len p.1.2
  have L' := local_central U' F V' rh.1 pre rg len p.1.2
  have br := branch_coefficients U F V p ps rh rp
  have br' := branch_coefficients U' F V' p ps rh rp
  have both := all_glue (all_mono (all_inv br') (Nat.le_add_right w w)) (mul (inv L') L) (all_mono br (Nat.le_add_right w w))
  apply all_mono (all_moved A B both)
  exact Nat.le_of_eq (by dsimp [w]; ring)

#print axioms computed_bound
end WellNestedWordProblem.Exchange.ChainRadius

import WNExchangeMinority
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Group

/-! Normalization of a signed equation around a base point and the literal
lower-degree equation at a minority branch. -/
namespace WellNestedWordProblem.Exchange.Mixed
variable {G : Type} [Group G]

def signed (b : Bool) (g : G) := if b then g else g⁻¹

def equation (signs : List (Bool × G)) (x : G) :=
  (signs.map (fun q => signed q.1 x * q.2)).prod

def conjugators (x : G) : G → List (Bool × G) → List (G × Bool)
  | _, [] => []
  | p,(b,c)::qs => (if b then p else p*x⁻¹,b)::conjugators x (p*(signed b x*c)) qs

def conjugate (c x : G) := c*x*c⁻¹

theorem normalize (x g : G) (qs : List (Bool × G)) (p : G) :
    ((conjugators x p qs).map (fun q => conjugate q.1 (signed q.2 g))).prod =
      conjugate p (equation qs (g*x) * (equation qs x)⁻¹) := by
  induction qs generalizing p with
  | nil => simp [conjugators,conjugate,equation]
  | cons a q ih =>
    obtain ⟨b,c⟩ := a
    simp only [conjugators,List.map_cons,List.prod_cons]
    rw [ih]
    cases b <;> simp [conjugate,equation,signed,mul_assoc]

theorem normalized_unit (x g : G) (qs : List (Bool × G)) (same : equation qs (g*x) = equation qs x) :
    ((conjugators x 1 qs).map (fun q => conjugate q.1 (signed q.2 g))).prod = 1 := by
  rw [normalize x g qs 1,same]; simp [conjugate]

/-- Changing any chosen subset of baseline factors multiplies their full
product on the left by the ordered product of the conjugated changes. -/
def changes : G → List (G × G × Bool) → List G
  | _, [] => []
  | p,(x,y,b)::qs =>
    (if b then [conjugate p (y*x⁻¹)] else []) ++ changes (p*x) qs

theorem changed_product (p : G) (qs : List (G × G × Bool)) :
    (changes p qs).prod =
      conjugate p ((qs.map (fun q => if q.2.2 then q.2.1 else q.1)).prod *
        (qs.map Prod.fst).prod⁻¹) := by
  induction qs generalizing p with
  | nil => simp [changes,conjugate]
  | cons a q ih =>
    obtain ⟨x,y,b⟩ := a
    cases b <;> simp [changes,ih,conjugate,mul_assoc]

inductive Symbol (G : Type) where
  | const (v : G)
  | var (sign : Bool)

def atom (x : G) : Symbol G → G
  | .const v => v
  | .var s => signed s x

def read (x : G) (w : List (Symbol G)) := (w.map (atom x)).prod

def degree (w : List (Symbol G)) := (w.map (fun | .const _ => 0 | .var _ => 1)).sum

def flip : Symbol G → Symbol G
  | .const v => .const v⁻¹
  | .var s => .var (!s)

def inverse (w : List (Symbol G)) := (w.map flip).reverse

theorem read_inverse (x : G) (w : List (Symbol G)) : read x (inverse w) = (read x w)⁻¹ := by
  have hf (a : Symbol G) : atom x (flip a) = (atom x a)⁻¹ := by
    cases a with
    | const a => rfl
    | var b => cases b <;> simp [signed,atom,flip]
  simp only [read,inverse,List.map_reverse,List.map_map,Function.comp_def,hf,List.prod_inv_reverse]

omit [Group G] in
@[simp] theorem degree_append (v w : List (Symbol G)) : degree (v++w) = degree v + degree w := by
  simp [degree]

theorem degree_inverse (w : List (Symbol G)) : degree (inverse w) = degree w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a <;> simp [inverse,degree,flip,List.sum_append,Nat.add_comm] at ih ⊢ <;> exact ih

/-- One child contributes the variable exactly when it is in the chosen set.
Otherwise its whole group value is a constant in the new equation. -/
def childWord (h u v c : G) (sign keep : Bool) : List (Symbol G) :=
  if keep then
    if sign then [.const (c*u),.var true,.const (v*c⁻¹)]
    else [.const (c*v⁻¹),.var false,.const (u⁻¹*c⁻¹)]
  else [.const (conjugate c (signed sign (u*h*v)))]

theorem child_read (h u v c x : G) (sign keep : Bool) :
    read x (childWord h u v c sign keep) =
      conjugate c (signed sign (u * (if keep then x else h) * v)) := by
  cases keep <;> cases sign <;> simp [childWord,conjugate,read,atom,signed,mul_assoc]

theorem child_degree (h u v c : G) (sign keep : Bool) :
    degree (childWord h u v c sign keep) = if keep then 1 else 0 := by
  cases keep <;> cases sign <;> rfl

def branch (h u v : G) (jobs : List (G × Bool × Bool)) : List (Symbol G) :=
  [.const v] ++ jobs.flatMap (fun q => childWord h u v q.1 q.2.1 q.2.2) ++ [.const u]

def F (h u v x : G) (jobs : List (G × Bool × Bool)) :=
  v * (jobs.map (fun q => conjugate q.1 (signed q.2.1 (u * (if q.2.2 then x else h) * v)))).prod * u

theorem branch_read (h u v x : G) (jobs : List (G × Bool × Bool)) :
    read x (branch h u v jobs) = F h u v x jobs := by
  have inner (ls : List (G × Bool × Bool)) :
      read x (ls.flatMap (fun q => childWord h u v q.1 q.2.1 q.2.2)) =
        (ls.map (fun q => conjugate q.1 (signed q.2.1 (u*(if q.2.2 then x else h)*v)))).prod := by
    induction ls with
    | nil => rfl
    | cons a l ih =>
      rw [List.flatMap_cons,show ∀ a b : List (Symbol G), read x (a++b) = read x a*read x b by
        intro a b; simp [read],child_read,ih]
      rfl
  simpa [read,branch,F,atom,mul_assoc] using congrArg (fun a : G => v*a*u) (inner jobs)

theorem branch_degree (h u v : G) (jobs : List (G × Bool × Bool)) :
    degree (branch h u v jobs) = jobs.countP (fun q => q.2.2) := by
  have inner (ls : List (G × Bool × Bool)) :
      degree (ls.flatMap (fun q => childWord h u v q.1 q.2.1 q.2.2)) = ls.countP (fun q => q.2.2) := by
    induction ls with
    | nil => rfl
    | cons a l ih => simp [child_degree,ih,List.countP_cons,Nat.add_comm]
  simpa [branch,degree] using inner jobs

def comparison (h u v u' v' : G) (jobs : List (G × Bool × Bool)) :=
  inverse (branch h u' v' jobs) ++ branch h u v jobs

theorem comparison_degree (h u v u' v' : G) (jobs : List (G × Bool × Bool)) :
    degree (comparison h u v u' v' jobs) = 2*jobs.countP (fun q => q.2.2) := by
  simp [comparison,degree_inverse,branch_degree,two_mul]

theorem comparison_read (h u v u' v' x : G) (jobs : List (G × Bool × Bool)) :
    read x (comparison h u v u' v' jobs) = (F h u' v' x jobs)⁻¹ * F h u v x jobs := by
  rw [show read x (comparison h u v u' v' jobs) =
    read x (inverse (branch h u' v' jobs)) * read x (branch h u v jobs) by simp [comparison,read],
    read_inverse,branch_read,branch_read]

/-- The same explicit polynomial is used for every possible x. -/
theorem lower_equation (h u v u' v' x : G) (jobs : List (G × Bool × Bool)) (m : Nat)
    (drop : 2 * jobs.countP (fun q => q.2.2) < m)
    (agreement : F h u v x jobs = F h u' v' x jobs) :
    ∃ w : List (Symbol G), degree w = 2*jobs.countP (fun q => q.2.2) ∧ degree w < m ∧ read x w = 1 :=
  ⟨comparison h u v u' v' jobs,comparison_degree ..,(comparison_degree h u v u' v' jobs) ▸ drop,by simp [comparison_read,agreement]⟩

structure Normal (G : Type) where
  front : G
  slots : List (Bool × G)

def collect : List (Symbol G) → Normal G
  | [] => ⟨1,[]⟩
  | .const c :: w => ⟨c*(collect w).front,(collect w).slots⟩
  | .var b :: w => ⟨1,(b,(collect w).front)::(collect w).slots⟩

theorem collected (x : G) (w : List (Symbol G)) :
    (collect w).front * equation (collect w).slots x = read x w ∧
    (collect w).slots.length = degree w := by
  induction w with
  | nil => simp [collect,equation,read,degree]
  | cons a w ih =>
    have hv := ih.1
    have hd := ih.2
    cases a with
    | const c => simp [collect,read,degree,atom,mul_assoc] at hv hd ⊢; exact ⟨hv,hd⟩
    | var b =>
      simp only [collect,one_mul]
      rw [show equation ((b,(collect w).front)::(collect w).slots) x =
        signed b x * ((collect w).front * equation (collect w).slots x) by simp [equation,mul_assoc]]
      simp [read,degree,atom,hv,hd,Nat.add_comm]

def leftPart (s : Bool) (u v : G) := if s then u else v⁻¹
def rightPart (s : Bool) (u v : G) := if s then v else u⁻¹

theorem sandwich (s : Bool) (x u v : G) :
    signed s (u*x*v) = leftPart s u v * signed s x * rightPart s u v := by
  cases s <;> simp [leftPart,rightPart,signed,mul_assoc]

/-- The normalized coefficient at each original sign change is just the
old coefficient or its conjugate by the baseline. -/
theorem adjacent_coefficient (x p c : G) (b : Bool) :
    (if b then p else p*x⁻¹)⁻¹ * (if !b then p*(signed b x*c) else p*(signed b x*c)*x⁻¹) =
      (if b then conjugate x c else c) := by
  cases b <;> simp [signed,conjugate,mul_assoc]

def constants (u h v : G) (mid : List (G × Bool)) :=
  (mid.map (fun p => conjugate p.1 (signed p.2 (u*h*v)))).prod

def connector (u h v c c' : G) (first last : Bool) (mid : List (G × Bool)) :=
  rightPart first u v * c⁻¹ * constants u h v mid * c' * leftPart last u v

/-- This is the entire coefficient between consecutive chosen variable slots,
also when unchosen slots lie between them. -/
theorem internal_coefficient (u h v c c' x : G) (first last : Bool) (mid : List (G × Bool)) :
    conjugate c (signed first (u*x*v)) * constants u h v mid * conjugate c' (signed last (u*x*v)) =
    c * leftPart first u v * signed first x * connector u h v c c' first last mid *
    signed last x * rightPart last u v * c'⁻¹ := by
  rw [sandwich first x u v,sandwich last x u v]
  simp only [conjugate,connector,mul_assoc]

/-- When there is no intervening child, the switch coefficient is a conjugate
of the original normalized coefficient, with no new random factor. -/
theorem immediate_switch (u h v c c' : G) (first : Bool) :
    connector u h v c c' first (!first) [] = conjugate (rightPart first u v) (c⁻¹*c') := by
  cases first <;> simp [connector,constants,rightPart,leftPart,conjugate,mul_assoc]

theorem lower_normal (h u v u' v' x : G) (jobs : List (G × Bool × Bool)) (m : Nat)
    (drop : 2*jobs.countP (fun q => q.2.2) < m)
    (agreement : F h u v x jobs = F h u' v' x jobs) :
    ∃ (p : Normal G), p.slots.length = 2*jobs.countP (fun q => q.2.2) ∧
      p.slots.length < m ∧ equation p.slots x = p.front⁻¹ := by
  obtain ⟨w,sz,small,unit⟩ := lower_equation h u v u' v' x jobs m drop agreement
  obtain ⟨ev,len⟩ := collected x w
  refine ⟨collect w,len.trans sz,len ▸ small,?_⟩
  rw [unit] at ev
  exact (eq_inv_of_mul_eq_one_right ev)

#print axioms lower_normal
#print axioms internal_coefficient
#print axioms adjacent_coefficient
#print axioms changed_product
#print axioms normalized_unit
#print axioms lower_equation
end WellNestedWordProblem.Exchange.Mixed

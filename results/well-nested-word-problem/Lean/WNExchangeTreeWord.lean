import WNExchangeExpand

/-! A common signed-letter template for the expanded comparison. Each
auxiliary letter has its own node address. The template is independent of
all sampled group values, including the two values of the chosen cell. -/
namespace WellNestedWordProblem.Exchange.TreeWord
open WellNestedWordProblem.Exchange.Mixed (signed conjugate)
open WellNestedWordProblem.Exchange.Minority WellNestedWordProblem.Exchange.Expand
variable {d : Nat} {I G A B : Type} [Group G]

inductive Slot (d : Nat) (I : Type)
  | row (i : I)
  | left (path : List (Fin d))
  | right (path : List (Fin d))
  | coefficient (path : List (Fin d)) (j : Fin d)

abbrev Word (A : Type) := List (A × Bool)
def atom (a : A) : Word A := [(a,true)]
def inverse (u : Word A) : Word A := u.reverse.map (fun p => (p.1,!p.2))
def sign (b : Bool) (u : Word A) := if b then u else inverse u
def rename (f : A → B) (u : Word A) : Word B := u.map (fun p => (f p.1,p.2))
def value (f : A → G) (u : Word A) : G := (u.map (fun p => signed p.2 (f p.1))).prod

@[simp] theorem atom_value (f : A → G) (a : A) : value f (atom a) = f a := by simp [value,atom,signed]
@[simp] theorem append_value (f : A → G) (u v : Word A) : value f (u++v) = value f u * value f v := by simp [value]
@[simp] theorem inverse_value (f : A → G) (u : Word A) : value f (inverse u) = (value f u)⁻¹ := by
  have flip (p : A×Bool) : signed (!p.2) (f p.1) = (signed p.2 (f p.1))⁻¹ := by cases p with | mk a b => cases b <;> simp [signed]
  unfold value
  rw [List.prod_inv_reverse]
  simp [inverse,List.map_map,Function.comp_def,flip]
@[simp] theorem sign_value (f : A → G) (b : Bool) (u : Word A) : value f (sign b u) = signed b (value f u) := by
  cases b <;> simp [sign,signed]
theorem block_value (f : A→G) (ls : List B) (u : B → Word A) : value f (ls.flatMap u) = (ls.map (fun j => value f (u j))).prod := by
  induction ls with
  | nil => rfl
  | cons j js ih => simp [ih]
theorem rename_value (f : B → G) (g : A→B) (u : Word A) : value f (rename g u) = value (f ∘ g) u := by simp [value,rename,Function.comp_def]

def descend (j : Fin d) : Slot d I → Slot d I
  | .row x => .row x
  | .left p => .left (j::p)
  | .right p => .right (j::p)
  | .coefficient p i => .coefficient (j::p) i

def emit (b : List (Fin d) → Fin d → Bool) : Tree d I → Word (Slot d I)
  | .leaf i => atom (.row i)
  | .node child => inverse (atom (.right []) ++ (List.finRange d).flatMap (fun j =>
      let sub := rename (descend j) (emit (fun p => b (j::p)) (child j))
      atom (.coefficient [] j) ++ sign (b [] j) (atom (.left []) ++ sub ++ atom (.right [])) ++
        inverse (atom (.coefficient [] j))) ++ atom (.left []))

def supply (o : List (Fin d) → Op d G) (y : I→G) : Slot d I → G
  | .row i => y i
  | .left p => (o p).u
  | .right p => (o p).v
  | .coefficient p i => (o p).coeff i

theorem expanded (o : List (Fin d) → Op d G) (y : I → G) (t : Tree d I) :
    value (supply o y) (emit (fun p => (o p).sign) t) = evaluate o y t := by
  induction t generalizing o with
  | leaf i => simp [emit,evaluate,supply]
  | node child ih =>
    have localEq (j : Fin d) : supply o y ∘ descend j = supply (fun p => o (j::p)) y := by
      funext z; cases z <;> rfl
    simp only [emit,evaluate,Op.apply,inverse_value,append_value,block_value,atom_value,
      sign_value,rename_value,localEq,ih,supply,conjugate]

#print axioms expanded
end WellNestedWordProblem.Exchange.TreeWord

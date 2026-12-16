import WNExchangeMixed
import Mathlib.Data.List.FinRange

/-! Contraction of uniform child expansions and cancellation outside a
distinguished node of the mixed-equation expansion. -/
namespace WellNestedWordProblem.Exchange.Expand
open WellNestedWordProblem.Exchange.Mixed WellNestedWordProblem.Exchange.Minority
variable {d : Nat} {G I : Type} [Group G]

structure Op (d : Nat) (G : Type) where
  u : G
  v : G
  coeff : Fin d → G
  sign : Fin d → Bool

def Op.apply (p : Op d G) (rows : Fin d → G) : G :=
  (p.v * ((List.finRange d).map (fun j =>
    conjugate (p.coeff j) (signed (p.sign j) (p.u*rows j*p.v)))).prod * p.u)⁻¹

/-- Formula (14) turns arbitrary independent auxiliary values u,v into an
operation which fixes the row h on every uniform substitution available in
the successful box. -/
theorem diagonal (p : Op d G) (h : G)
    (eq : (p.u*h*p.v) * ((List.finRange d).map (fun j =>
      conjugate (p.coeff j) (signed (p.sign j) (p.u*h*p.v)))).prod = 1) :
    p.apply (fun _ => h) = h := by
  let b := ((List.finRange d).map (fun j => conjugate (p.coeff j) (signed (p.sign j) (p.u*h*p.v)))).prod
  change (p.u*h*p.v)*b = 1 at eq
  change (p.v*b*p.u)⁻¹ = h
  rw [eq_inv_of_mul_eq_one_right eq]
  simp [mul_assoc]

private theorem product_slot {A : Type} (ls : List A) (i : A) (hi : i∈ls) (nd : ls.Nodup)
    (f g : A → G) (same : ∀ j∈ls, j ≠ i → f j = g j)
    (eq : (ls.map f).prod = (ls.map g).prod) : f i = g i := by
  induction ls with
  | nil => contradiction
  | cons j js ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    simp only [List.map_cons,List.prod_cons] at eq
    by_cases hit : j=i
    · subst j
      have e : js.map f = js.map g := List.map_congr_left (fun j h => same j (by simp [h]) (fun q => fresh (q ▸ h)))
      rw [e] at eq; exact mul_right_cancel eq
    · rw [same j (by simp) hit] at eq
      exact ih ((List.mem_cons.mp hi).resolve_left (Ne.symm hit)) tail
        (fun j h => same j (by simp [h])) (mul_left_cancel eq)

theorem cancel_child (p : Op d G) (i : Fin d) (a b : Fin d → G)
    (same : ∀ j, j ≠ i → a j = b j) (eq : p.apply a = p.apply b) : a i = b i := by
  unfold Op.apply at eq
  have slots := mul_left_cancel (mul_right_cancel (inv_injective eq))
  have s := product_slot (List.finRange d) i (List.mem_finRange _) (List.nodup_finRange _)
    _ _ (fun j _ hj => by rw [same j hj]) slots
  have h := mul_left_cancel (mul_right_cancel s)
  cases hs : p.sign i with
  | false => simp only [hs,signed,Bool.false_eq_true,ite_false,inv_inj,mul_left_inj,mul_right_inj] at h; exact h
  | true => simp only [hs,signed,ite_true,mul_left_inj,mul_right_inj] at h; exact h

/-- A one-hole context stores a fixed evaluated sibling in every other child.
Its action is injective in the hole, through arbitrary signs and nesting. -/
inductive Context (d : Nat) (G : Type) where
  | hole
  | parent (op : Op d G) (i : Fin d) (siblings : Fin d → G) (inner : Context d G)

def Context.fill : Context d G → G → G
  | .hole,x => x
  | .parent p i siblings ctx,x => p.apply (Function.update siblings i (ctx.fill x))

theorem Context.injective (ctx : Context d G) : Function.Injective ctx.fill := by
  induction ctx with
  | hole => exact fun _ _ h => h
  | parent p i siblings ctx ih =>
    intro x y h
    apply ih
    have q := cancel_child p i _ _ (fun j hj => by simp [Function.update,hj]) h
    simpa using q

def evaluate (ops : List (Fin d) → Op d G) (row : I → G) : Tree d I → G
  | .leaf i => row i
  | .node children => (ops []).apply (fun j => evaluate (fun path => ops (j::path)) row (children j))

theorem uniform_contract (ops : List (Fin d) → Op d G) (row : I → G) (color : I → Bool)
    (b : Bool) (h : G) (t : Tree d I) (mono : Uniform color b t)
    (value : ∀ i, color i = b → row i = h) (fixed : ∀ path, (ops path).apply (fun _ => h) = h) :
    evaluate ops row t = h := by
  induction t generalizing ops with
  | leaf i => exact value i mono
  | node f ih =>
    change (ops []).apply _ = _
    have eq := funext (fun j => ih j (fun path => ops (j::path)) (mono j) (fun path => fixed (j::path)))
    exact (congrArg (Op.apply (ops [])) eq).trans (fixed [])

/-- The two interchanges use the same outside word. If their distinguished
branches have the same selected child set J and differ only in the auxiliary
pair, their local expressions F agree. -/
theorem local_equation (ctx : Context d G) (h h' u v u' v' : G)
    (jobs : List (G × Bool × Bool))
    (equal : ctx.fill (F h u v h' jobs)⁻¹ = ctx.fill (F h u' v' h' jobs)⁻¹) :
    F h u v h' jobs = F h u' v' h' jobs := inv_injective (ctx.injective equal)

#print axioms diagonal
#print axioms uniform_contract
#print axioms local_equation
end WellNestedWordProblem.Exchange.Expand

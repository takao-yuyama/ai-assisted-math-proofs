import WNPathShape
import WNPathEquations

/-! Coefficients are stored at every gap of a row, including both ends.
They therefore retain equations on individual coefficients even if two
different substitutions induce the same function on ordinary group inputs. -/
namespace WellNestedWordProblem.PathCoefficients
open WellNestedWordProblem.PathEquations
variable {I A B C : Type}

/-- One constant at each gap of the prescribed sequence of variable slots. -/
inductive Row (A : Type) : List I→Type
  | endRow (c : A) : Row A []
  | next {i : I} {v : List I} (c : A) (r : Row A v) : Row A (i::v)

def Row.map (f : A→B) : {v : List I}→Row A v→Row B v
  | _, .endRow c => .endRow (f c)
  | _, .next c r => .next (f c) (r.map f)

def lead (mul : A→A→A) (c : A) : {v : List I}→Row A v→Row A v
  | _, .endRow d => .endRow (mul c d)
  | _, .next d r => .next (mul c d) r

def join (mul : A→A→A) {u v : List I} (p : Row A u) (q : Row A v) : Row A (u++v) :=
  match p with
  | .endRow c => lead mul c q
  | .next c r => .next c (join mul r q)

def subst (mul : A→A→A) {s : I→List I} (input : ∀ i,Row A (s i)) {v : List I}
    (p : Row A v) : Row A (v.flatMap s) :=
  match p with
  | .endRow c => .endRow c
  | @Row.next _ _ i _ c r => lead mul c (join mul (input i) (subst mul input r))

theorem map_lead (f : A→B) (m : A→A→A) (n : B→B→B) (h : ∀a b,f (m a b)=n (f a) (f b))
    (c : A) {v : List I} (q : Row A v) : (lead m c q).map f=lead n (f c) (q.map f) := by
  cases q <;> simp [lead,Row.map,h]

theorem map_join (f : A→B) (m : A→A→A) (n : B→B→B) (h : ∀a b,f (m a b)=n (f a) (f b))
    {u v : List I} (p : Row A u) (q : Row A v) : (join m p q).map f=join n (p.map f) (q.map f) := by
  induction p with
  | endRow c => exact map_lead f m n h c q
  | next c r ih => simp [join,Row.map,ih]

theorem map_subst (f : A→B) (m : A→A→A) (n : B→B→B) (h : ∀a b,f (m a b)=n (f a) (f b))
    {s : I→List I} (input : ∀ i,Row A (s i)) {v : List I} (p : Row A v) :
    (subst m input p).map f=subst n (fun i => (input i).map f) (p.map f) := by
  induction p with
  | endRow c => rfl
  | next c r ih => simp [subst,Row.map,map_lead f m n h,map_join f m n h,ih]

def Row.get : {v : List I}→Row A v→Fin (v.length+1)→A
  | _, .endRow c, _ => c
  | _, .next c r, j => Fin.cases c (fun k => r.get k) j

def tab : (v : List I)→(Fin (v.length+1)→A)→Row A v
  | [],x => .endRow (x 0)
  | _::v,x => .next (x 0) (tab v (fun j => x j.succ))

@[simp] theorem get_tab (v : List I) (x : Fin (v.length+1)→A) (j) : (tab v x).get j=x j := by
  induction v with
  | nil => exact congrArg x (Fin.ext (by change 0=j.val; have hj : j.val<1 := j.isLt; omega))
  | cons i v ih => cases j using Fin.cases <;> simp [tab,Row.get,ih]

@[simp] theorem tab_get {v : List I} (r : Row A v) : tab v r.get=r := by
  induction r with
  | endRow c => rfl
  | @next i v c r ih => simpa [tab,Row.get] using congrArg (Row.next (i:=i) c) ih

@[simp] theorem get_map (f : A→B) {v : List I} (r : Row A v) (j) : (r.map f).get j=f (r.get j) := by
  induction r with
  | endRow c => rfl
  | next c r ih => cases j using Fin.cases <;> simp [Row.map,Row.get,ih]

abbrev Gaps (s : I→List I) := (i : I) × Fin ((s i).length+1)

def compose {s t : I→List I} (m : A→A→A) (x : Gaps s→A) (y : Gaps t→A) :
    Gaps (fun i => (s i).flatMap t)→A :=
  fun ij => (subst m (fun i => tab (t i) (fun k => y ⟨i,k⟩)) (tab (s ij.1) (fun k => x ⟨ij.1,k⟩))).get ij.2

theorem map_tab (f : A→B) (v : List I) (x : Fin (v.length+1)→A) :
    (tab v x).map f=tab v (fun j => f (x j)) := by
  calc
    _ = tab v ((tab v x).map f).get := (tab_get _).symm
    _ = _ := by apply congrArg (tab v); funext j; simp

def polys (G : Type) (s t : I→List I) :
    Gaps (fun i => (s i).flatMap t)→Expr G (Gaps s⊕Gaps t) :=
  compose Expr.mul (fun j => .var (.inl j)) (fun j => .var (.inr j))

theorem eval_polys {G : Type} [Group G] (s t : I→List I) (x : Gaps s→G) (y : Gaps t→G) (k) :
    (polys G s t k).eval (Sum.elim x y)=compose (·*·) x y k := by
  unfold polys compose
  rw [←get_map (Expr.eval (Sum.elim x y)), map_subst (Expr.eval (Sum.elim x y)) Expr.mul (·*·) (fun _ _ => rfl)]
  simp only [map_tab,Expr.eval,Sum.elim_inl,Sum.elim_inr]

theorem composition_closure {G : Type} [Group G] (s t : I→List I)
    {S : Set (Gaps s→G)} {T : Set (Gaps t→G)} {U : Set (Gaps (fun i => (s i).flatMap t)→G)}
    (paths : ∀x∈S,∀y∈T,compose (·*·) x y∈U) {x y} (hx : x∈Closure S) (hy : y∈Closure T) :
    compose (·*·) x y∈Closure U := by
  simpa only [eval_polys] using binary_closure (polys G s t) (fun a ha b hb =>
    by simpa only [eval_polys] using paths a ha b hb) hx hy

#print axioms composition_closure
end WellNestedWordProblem.PathCoefficients

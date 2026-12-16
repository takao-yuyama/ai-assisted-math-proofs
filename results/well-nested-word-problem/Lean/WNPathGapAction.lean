import WNIdempotentCoefficients
import WNInverseLoops
import Mathlib.Algebra.FreeMonoid.Basic

/-! An edge between two substitutions of one idempotent shape acts on
all scalar gap coordinates, with the same action for any inner tuple
having the prescribed inactive rows. -/
namespace WellNestedWordProblem.PathCoefficients
open WellNestedWordProblem.PathShape WellNestedWordProblem.PathEquations
variable {I G : Type} [Group G]

def Coeffs.count : Coeffs G→ℕ | .single _ => 1 | .next _ v => v.count+1
def Coeffs.atGap : Coeffs G→ℕ→G
  | .single a,0 => a
  | .single _,_+1 => 1
  | .next a _,0 => a
  | .next _ v,n+1 => v.atGap n

omit [Group G] in
theorem Coeffs.pos (v : Coeffs G) : 0<v.count := by cases v <;> simp [count]

theorem Coeffs.left_gap (v : Coeffs G) (l : G) (n : ℕ) :
    (v.left l).atGap n=(if n=0 then l else 1)*v.atGap n := by
  cases v <;> cases n <;> simp [left,atGap]

theorem Coeffs.right_gap (v : Coeffs G) (r : G) (n : ℕ) (h : n<v.count) :
    (v.right r).atGap n=v.atGap n*(if n+1=v.count then r else 1) := by
  induction v generalizing n with
  | single a =>
    have zero : n=0 := by simpa [count] using h
    subst n
    rfl
  | next a v ih =>
    cases n with
    | zero => simp [right,atGap,count,Nat.ne_of_gt (pos v)]
    | succ n =>
      have small : n<v.count := by simpa [count] using h
      simpa [right,atGap,count] using ih n small

omit [Group G] in
theorem count_row {u : List I} (p : Row G u) : p.coeffs.count=u.length+1 := by
  induction p <;> simp_all [Row.coeffs,Coeffs.count]

theorem get_gap {u : List I} (p : Row G u) (n : Fin (u.length+1)) :
    p.coeffs.atGap n.val=p.get n := by
  induction p with
  | endRow c =>
    have zero : n.val=0 := by have h : n.val<1 := n.isLt; omega
    rw [zero]
    rfl
  | next c p ih => cases n using Fin.cases <;> simp [Row.coeffs,Coeffs.atGap,Row.get,ih]

theorem flattened {s : Shape I} (idem : s*s=s) (j : I) : (s.slots j).flatMap s.slots=s.slots j :=
  congrArg (fun z : Shape I => z.slots j) idem

def composeIdem {s : Shape I} (idem : s*s=s) (x y : Gaps s.slots→G) : Gaps s.slots→G :=
  fun ⟨i,k⟩ => compose (·*·) x y ⟨i,k.cast (congrArg (fun l : List I => l.length+1) (flattened idem i).symm)⟩

def Inactive {s : Shape I} (beta : I→G) (y : Gaps s.slots→G) := ∀ i,s.slots i=[] → y ⟨i,0⟩=beta i

omit [Group G] in
private theorem tab_dead (u : List I) (h : u=[]) (y : Fin (u.length+1)→G) :
    (tab u y).coeffs=.single (y 0) := by subst u; rfl

private theorem fixed {s : Shape I} (idem : s*s=s) {i : I} (dead : s.slots i=[])
    (x y : Gaps s.slots→G) (k : Fin ((s.slots i).length+1)) : composeIdem idem x y ⟨i,k⟩=x ⟨i,k⟩ := by
  let B (j : I) := tab (s.slots j) (fun t => y ⟨j,t⟩)
  have constRow (u : List I) (du : u=[]) (v : Fin (u.length+1)→G) (t : Fin ((u.flatMap s.slots).length+1))
      (k' : Fin (u.length+1)) : (subst (·*·) B (tab u v)).get t=v k' := by
    subst u
    exact congrArg v (Fin.ext (by change 0=k'.val; have h : k'.val<1 := k'.isLt; omega))
  exact constRow _ dead _ _ _

theorem inactive_result {s : Shape I} (idem : s*s=s) (x y : Gaps s.slots→G) :
    Inactive (s:=s) (fun i => x ⟨i,0⟩) (composeIdem idem x y) := fun _ dead => fixed idem dead x y 0

private def wordExpr {J : Type} : List J→Expr G J
  | [] => .const 1
  | a::as => .mul (.var a) (wordExpr as)

private theorem word_eval {J : Type} (v : J→G) (w : FreeMonoid J) :
    (wordExpr w.toList).eval v=FreeMonoid.lift v w := by
  rw [FreeMonoid.lift_apply]
  induction w.toList with
  | nil => rfl
  | cons a l ih => simp [wordExpr,Expr.eval,ih]

/-- A single pair of coefficient expressions per gap works for all outer
and inner tuples of this shape and all choices of the inactive rows. -/
theorem polynomial_edge {s : Shape I} (idem : s*s=s) :
    ∃ P : Gaps s.slots→Expr G (Gaps s.slots⊕I) × Expr G (Gaps s.slots⊕I),
    ∀ x beta y,Inactive beta y → composeIdem idem x y=WellNestedWordProblem.InverseLoops.act
      (fun k => ((P k).1.eval (Sum.elim x beta),(P k).2.eval (Sum.elim x beta))) y := by
  classical
  let J := Gaps s.slots⊕I
  have row (i : I) : ∃ P : Fin ((s.slots i).length+1)→Expr G J × Expr G J,∀ x beta y,
      Inactive beta y → ∀ k,composeIdem idem x y ⟨i,k⟩=
        (P k).1.eval (Sum.elim x beta)*y ⟨i,k⟩*((P k).2.eval (Sum.elim x beta))⁻¹ := by
    by_cases dead : s.slots i=[]
    · refine ⟨fun k => (.mul (.var (.inl ⟨i,k⟩)) (.inv (.var (.inr i))),.const 1),fun x beta y h k => ?_⟩
      have len : (s.slots i).length=0 := by rw [dead]; rfl
      have eq : k=0 := Fin.ext (by have ht := k.isLt; change k.val=0; omega)
      rw [eq,fixed idem dead]
      simp [Expr.eval,h i dead,mul_assoc]
    · let p := tab (s.slots i) (fun k => FreeMonoid.of (.inl ⟨i,k⟩ : J))
      obtain ⟨l,r,all⟩ := idempotent_row_natural idem (fun i => FreeMonoid.of (.inr i : J)) i dead p
      refine ⟨fun k => (if k.val=0 then wordExpr l.toList else .const 1,
        if k.val=(s.slots i).length then .inv (wordExpr r.toList) else .const 1),?_⟩
      intro x beta y h k
      let v := Sum.elim x beta
      let f := FreeMonoid.lift v
      let B (j : I) := tab (s.slots j) (fun t => y ⟨j,t⟩)
      have one (j : J) : f (FreeMonoid.of j)=v j := by simp [f]
      have e := all G f B (fun j hj => by rw [tab_dead _ hj,one]; exact congrArg Coeffs.single (h j hj))
      have eq := congrArg (fun a : Coeffs G => a.atGap k.val) e
      have hk : k.val<(B i).coeffs.count := by rw [count_row]; exact k.isLt
      rw [Coeffs.left_gap,Coeffs.right_gap _ _ _ hk,count_row,get_gap (B i) k] at eq
      simp only [p,map_tab,one,v,Sum.elim_inl] at eq
      let k' : Fin (((s.slots i).flatMap s.slots).length+1) := k.cast (congrArg (fun l : List I => l.length+1) (flattened idem i).symm)
      change (subst (·*·) B (tab (s.slots i) (fun t => x ⟨i,t⟩))).get k' = _
      rw [←get_gap]
      apply eq.trans
      simp only [B,get_tab,Nat.add_left_inj]
      split_ifs <;> simp [Expr.eval,word_eval,f,v,mul_assoc]
  choose P h using row
  exact ⟨fun k => P k.1 k.2,fun x beta y hy => funext (fun ⟨i,k⟩ => h i x beta y hy k)⟩

noncomputable def labelPolys {s : Shape I} (idem : s*s=s) :=
  (polynomial_edge (G:=G) idem).choose

def labelEval {s : Shape I} (x : Gaps s.slots→G) (beta : I→G)
    (P : Gaps s.slots→Expr G (Gaps s.slots⊕I) × Expr G (Gaps s.slots⊕I)) :=
  fun k => ((P k).1.eval (Sum.elim x beta),(P k).2.eval (Sum.elim x beta))

theorem label_spec {s : Shape I} (idem : s*s=s) (x : Gaps s.slots→G) (beta : I→G)
    (y : Gaps s.slots→G) (h : Inactive beta y) :
    composeIdem idem x y=WellNestedWordProblem.InverseLoops.act (labelEval x beta (labelPolys idem)) y :=
  (polynomial_edge (G:=G) idem).choose_spec x beta y h

theorem edge_action {s : Shape I} (idem : s*s=s) (x : Gaps s.slots→G) (beta : I→G) :
    ∃ u : Gaps s.slots→G×G,∀ y,Inactive beta y → composeIdem idem x y=WellNestedWordProblem.InverseLoops.act u y :=
  ⟨_,label_spec idem x beta⟩

#print axioms edge_action
end WellNestedWordProblem.PathCoefficients

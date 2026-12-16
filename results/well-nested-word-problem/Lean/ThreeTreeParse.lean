import ThreeTreeContext

/-! A finite linear grammar supplies an intermediate weight in a bounded union of
intervals. Child ranks and branching are bounded directly from its production table. -/

namespace WellNestedWordProblem.ThreeTree
namespace Grammar
open WellNestedWordProblem.WellNestedInsertion

theorem nsum_append (l r : List α) (f : α→Nat) : nsum (l++r) f = nsum l f+nsum r f := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih, Nat.add_assoc]

theorem nsum_flatMap (l : List α) (r : α→List β) (f : β→Nat) :
    nsum (l.flatMap r) f = nsum l (fun x => nsum (r x) f) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [nsum_append, ih]

theorem nsum_eq (l : List α) {f g : α→Nat} (same : ∀ i∈l, f i=g i) : nsum l f=nsum l g :=
  Nat.le_antisymm (nsum_le _ (fun i hi => Nat.le_of_eq (same i hi)))
    (nsum_le _ (fun i hi => Nat.le_of_eq (same i hi).symm))

theorem nsum_swap (l : List α) (r : List β) (f : α→β→Nat) :
    nsum l (fun x => nsum r (f x)) = nsum r (fun y => nsum l (fun x => f x y)) := by
  induction l with
  | nil =>
    change 0=nsum r (fun _ => 0)
    rw [nsum_const, Nat.mul_zero]
  | cons a l ih =>
    change nsum r (f a)+nsum l (fun x => nsum r (f x)) = nsum r (fun y => f a y + nsum l (fun x => f x y))
    rw [nsum_add, ih]

theorem nsum_member (l : List α) (f : α→Nat) {x : α} (hx : x∈l) : f x≤nsum l f := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rcases List.mem_cons.mp hx with eq|rest
    · subst a; simp
    · have := ih rest; simp; omega

private theorem indicator [DecidableEq α] (l : List α) (x : α) (n : Nat) (nd : l.Nodup) :
    nsum l (fun s => if x=s then n else 0) = if x∈l then n else 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    by_cases same : x=a <;> simp_all

private theorem for_row {n : Nat} (row : List (Fin n×Nat)) (args : Fin n→Tuple T) (f : T→Nat) :
    nsum (List.finRange n) (fun s => nsum (row.filterMap (fun r => if r.1=s then some r.2 else none))
      (fun j => nsum (args s j) f)) = nsum row (fun r => nsum (args r.1 r.2) f) := by
  induction row with
  | nil => simp [nsum_const]
  | cons r row ih =>
    let terms := fun s => nsum (row.filterMap (fun p => if p.1=s then some p.2 else none)) (fun j => nsum (args s j) f)
    let head := fun s => if r.1=s then nsum (args r.1 r.2) f else 0
    have split (s : Fin n) (_ : s∈List.finRange n) :
        nsum ((r::row).filterMap (fun p => if p.1=s then some p.2 else none)) (fun j => nsum (args s j) f)
          = head s + terms s := by
      by_cases eq : r.1=s <;> simp [eq, head, terms]
    rw [nsum_eq _ split, nsum_add]
    have nodup : (List.finRange n).Nodup := List.nodup_finRange n
    have total := indicator (List.finRange n) r.1 (nsum (args r.1 r.2) f) nodup
    simp only [head, terms, total, List.mem_finRange, ite_true, ih, nsum_cons]

theorem child_weights (π : Rule N T) (args : Fin π.n → Tuple T) (f : T→Nat) (c : Context T) :
    nsum (List.finRange π.n) (fun s => markWeight f (focus π args s c) (args s)) =
      markWeight f c (π.eval args) := by
  unfold markWeight
  simp only [holes_focus, nsum_flatMap]
  rw [nsum_swap]
  apply nsum_eq
  intro i _
  exact (for_row (π.refs i) args f).trans (nsum_flatMap _ _ _).symm

def refCap (π : Rule N T) : Nat := 1+nsum π.output.flatten (fun r => r.2)
def rankCap (rs : List (Rule N T)) : Nat := 1+nsum rs refCap
def branchCap (rs : List (Rule N T)) : Nat := 1+nsum rs (fun π => π.n)

theorem finite_rank {rs : List (Rule N T)} {π : Rule N T} (hm : π∈rs) : RuleBound (rankCap rs) π := by
  intro i r hr
  have inside : r∈π.output.flatten := by
    by_cases hi : i<π.output.length
    · apply List.mem_flatten.mpr
      refine ⟨π.output[i], List.getElem_mem hi, ?_⟩
      simpa [Rule.refs, List.getD_eq_getElem?_getD, hi] using hr
    · simp [Rule.refs, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : π.output.length≤i)] at hr
  have a := nsum_member π.output.flatten (fun r => r.2) inside
  have b := nsum_member rs refCap hm
  dsimp [refCap] at b
  unfold rankCap
  omega

theorem finite_branch {rs : List (Rule N T)} {π : Rule N T} (hm : π∈rs) : π.n≤branchCap rs := by
  have q := nsum_member rs (fun p => p.n) hm
  unfold branchCap; omega

/-- The grammar may erase a component: only the holes actually present contribute. -/
structure Pick (rs : List (Rule N T)) (start : N) (f : T→Nat) (w : Word T) (P : Nat) where
  label : Slot N T
  xs : Tuple T
  ctx : Context T
  realized : Raw rs label xs
  rebuild : plug ctx xs=w
  admits : Admits rs start ctx label
  distinct : (holes ctx).Nodup
  bounds : ∀ j∈holes ctx, j<rankCap rs
  lower : P≤2*(branchCap rs)*markWeight f ctx xs
  upper : 2*markWeight f ctx xs≤P

private theorem one_literal (c : Context T) (f : T→Nat) (t : T) (safe : (holes c).Nodup)
    (binary : f t≤1) : markWeight f c (single [t])≤1 := by
  let l := holes c
  have each (j : Nat) (_ : j∈l) : nsum (single [t] j) f = (if 0=j then f t else 0) := by
    cases j <;> simp [single]
  rw [markWeight, nsum_eq l each, indicator l 0 (f t) safe]
  split <;> omega

private theorem descend {rs : List (Rule N T)} {start : N} {s : Slot N T} {xs : Tuple T}
    (lin : ∀ π∈rs, π.Linear) (f : T→Nat) (binary : ∀t, f t≤1)
    (P : Nat) (big : 2≤P) (der : Raw rs s xs) (c : Context T) (safe : (holes c).Nodup)
    (adm : Admits rs start c s) (large : P<2*markWeight f c xs) :
    Nonempty (Pick rs start f (plug c xs) P) := by
  induction der generalizing c with
  | literal t =>
    have a := one_literal c f t safe (binary t)
    omega
  | prod π hm args kids ih =>
    let W := fun s => markWeight f (focus π args s c) (args s)
    have total := child_weights π args f c
    change nsum (List.finRange π.n) W = _ at total
    by_cases deep : ∃s, P<2*W s
    · obtain ⟨s,hs⟩ := deep
      have d := ih s (focus π args s c) (focus_linear _ (lin π hm) _ _ _ safe) (focus_admits π hm args kids s adm) hs
      rwa [focus_preserves] at d
    · have exists_large : ∃s, P≤2*(branchCap rs)*W s := by
        by_cases yes : ∃s, P≤2*(branchCap rs)*W s
        · exact yes
        · have each (s : Fin π.n) (_ : s∈List.finRange π.n) : 2*(branchCap rs)*W s ≤ P := by
            have ne : ¬P≤2*(branchCap rs)*W s := fun h => yes ⟨s,h⟩
            omega
          have sum := nsum_le (List.finRange π.n) each
          rw [nsum_mul, nsum_const, List.length_finRange, total] at sum
          have B := finite_branch hm
          have cap : 0<branchCap rs := by unfold branchCap; omega
          have bound := Nat.mul_le_mul_right P B
          have excessive := Nat.mul_lt_mul_of_pos_left large cap
          grind
      obtain ⟨s,low⟩ := exists_large
      have high : 2*W s≤P := Nat.le_of_not_gt (fun h => deep ⟨s,h⟩)
      exact ⟨⟨π.child s,args s,focus π args s c,kids s,focus_preserves π args s c,
        focus_admits π hm args kids s adm,focus_linear π (lin π hm) args s c safe,
        focus_bound π (finite_rank hm) args s c,low,high⟩⟩

/-- Every accepted word with at least two marks admits an interchangeable node whose
intervals together carry between P/(2B) and P/2 marks. -/
theorem extract {rs : List (Rule N T)} {start : N} (lin : ∀ π∈rs, π.Linear)
    (f : T→Nat) (binary : ∀ t, f t≤1) (w : Word T) (real : RawLanguage rs start w)
    (big : 2≤nsum w f) : Nonempty (Pick rs start f w (nsum w f)) := by
  obtain ⟨xs,der,h⟩ := real
  let c : Context T := [.inr 0]
  have eq : plug c xs=w := by simpa [c, plug] using h
  have sum : markWeight f c xs=nsum w f := by simp [c, markWeight, holes, h]
  have root : Admits rs start c (.name start) := by intro ys valid; exact ⟨ys,valid,by simp [c,plug]⟩
  have d := descend lin f binary (nsum w f) big der c (by simp [c,holes]) root (by omega)
  rwa [eq] at d

end Grammar
end WellNestedWordProblem.ThreeTree

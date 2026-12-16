import KanazawaSalvati.NestedOrder
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! A sibling can vary in just one circular gap of the distinguished
child. The interval through the seam is allowed and dealt with by rotation. -/
namespace WellNestedWordProblem.SiblingGap
open WellNestedMCFG
variable {A I T N G : Type}

def Isolate (col : A→I) (a b : I) (xs : List A) : Prop :=
  ∃ l mid r, xs=l++mid++r ∧ b∉l.map col ∧ a∉mid.map col ∧ b∉r.map col

private theorem first_of_mem (col : A→I) {a : I} {xs : List A} (h : a∈xs.map col) :
    ∃ l x r, xs=l++x::r ∧ col x=a ∧ a∉l.map col := by
  classical
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    by_cases hy : col y=a
    · exact ⟨[],y,ys,rfl,hy,by simp⟩
    · obtain ⟨l,x,r,eq,hx,ha⟩ := ih (by simpa [Ne.symm hy] using h)
      exact ⟨y::l,x,r,by rw [eq];rfl,hx,by simp [Ne.symm hy,ha]⟩

private theorem isolate_after (col : A→I) {a b : I} (ne : a≠b) (xs : List A)
    (safe : ¬[b,a,b].Sublist (xs.map col)) : Isolate col a b xs := by
  classical
  by_cases hb : b∈xs.map col
  · obtain ⟨l,x,r,rfl,xb,lb⟩ := first_of_mem col hb
    by_cases ha : a∈r.map col
    · obtain ⟨u,y,v,rfl,ya,ua⟩ := first_of_mem col ha
      refine ⟨l,x::u,y::v,by simp,lb,by simp [xb,ne,ua],?_⟩
      simp only [List.map_cons,ya,List.mem_cons,not_or]
      refine ⟨Ne.symm ne,?_⟩
      intro hit
      apply safe
      have ends : [a,b].Sublist (a::v.map col) :=
        .cons_cons a (List.singleton_sublist.mpr hit)
      have mid : [a,b].Sublist ((u.map col)++a::v.map col) := ends.trans (List.sublist_append_right ..)
      have all := (List.Sublist.cons_cons b mid).trans (List.sublist_append_right (l.map col) _)
      simpa [xb,ya] using all
    · exact ⟨l,x::r,[],by simp,lb,by simp [xb,ne,ha],by simp⟩
  · exact ⟨xs,[],[],by simp,hb,by simp,by simp⟩

private theorem prepend {col : A→I} {a b : I} {x : A} {xs : List A}
    (ne : col x≠b) (h : Isolate col a b xs) : Isolate col a b (x::xs) := by
  obtain ⟨l,mid,r,rfl,lb,ma,rb⟩ := h
  exact ⟨x::l,mid,r,rfl,by simp [lb,Ne.symm ne],ma,rb⟩

theorem circular_interval (col : A→I) {a b : I} (ne : a≠b) (xs : List A)
    (ab : ¬[a,b,a,b].Sublist (xs.map col)) (ba : ¬[b,a,b,a].Sublist (xs.map col)) :
    Isolate col a b xs ∨ Isolate col b a xs := by
  classical
  induction xs with
  | nil => exact Or.inl ⟨[],[],[],rfl,by simp,by simp,by simp⟩
  | cons x xs ih =>
    by_cases xa : col x=a
    · refine Or.inl (prepend (xa ▸ ne) (isolate_after col ne xs (fun h => ab ?_)))
      simpa only [List.map_cons,xa] using List.Sublist.cons_cons a h
    by_cases xb : col x=b
    · refine Or.inr (prepend (xb ▸ Ne.symm ne) (isolate_after col (Ne.symm ne) xs (fun h => ba ?_)))
      simpa only [List.map_cons,xb] using List.Sublist.cons_cons b h
    rcases ih (fun h => ab (.cons (col x) h)) (fun h => ba (.cons (col x) h)) with l|r
    · exact Or.inl (prepend xb l)
    · exact Or.inr (prepend xa r)

def child : Symbol T → Option Nat
  | .inl _ => none
  | .inr v => some v.1

theorem projected (xs : List (Symbol T)) :
    (xs.map child).filterMap id =
      (xs.filterMap (fun s => match s with | .inl _ => none | .inr v => some v)).map Prod.fst := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | inl t => exact ih
    | inr v => exact congrArg (List.cons v.1) ih

/-- Applied to original grammatical symbols, including terminals. -/
theorem rule_interval {p : Rule T N} {arity : N→Nat} (wn : p.WellNested arity)
    {a b : Nat} (distinct : a≠b) :
    Isolate child (some a) (some b) p.terms.flatten ∨ Isolate child (some b) (some a) p.terms.flatten := by
  have no {a b : Nat} (ne : a≠b) (h : [some a,some b,some a,some b].Sublist (p.terms.flatten.map child)) : False := by
    apply wn.noAlternation a b ne
    have e := h.filterMap id
    rw [projected] at e
    exact e
  exact circular_interval _ (by simpa using distinct) _ (no distinct) (no distinct.symm)

private theorem unchanged [Group G] (f g : A→G) (col : A→I) {b : I}
    (off : ∀x,col x≠b → f x=g x) (l : List A) (away : b∉l.map col) :
    (l.map f).prod=(l.map g).prod := by
  congr 1
  apply List.map_congr_left
  intro x hx
  exact off x (fun eq => away (eq ▸ List.mem_map_of_mem hx))

/-- Two successful substitutions agreeing away from one sibling give the
same group value on the whole interval in which that sibling can change. -/
theorem sibling_value [Group G] {col : A→I} {a b : I} {xs : List A}
    (gap : Isolate col a b xs ∨ Isolate col b a xs) (f g : A→G)
    (off : ∀x,col x≠b → f x=g x) (one : (xs.map f).prod=1) (one' : (xs.map g).prod=1) :
    ∃ l mid r, xs=l++mid++r ∧
      ((b∉l.map col ∧ b∉r.map col ∧ a∉mid.map col ∧ (mid.map f).prod=(mid.map g).prod) ∨
       (b∉mid.map col ∧ a∉l.map col ∧ a∉r.map col ∧ ((r++l).map f).prod=((r++l).map g).prod)) := by
  rcases gap with ⟨l,mid,r,rfl,lb,ma,rb⟩|⟨l,mid,r,rfl,la,mb,ra⟩
  · refine ⟨l,mid,r,rfl,Or.inl ⟨lb,rb,ma,?_⟩⟩
    have h := one.trans one'.symm
    simp only [List.map_append,List.prod_append] at h
    rw [unchanged f g col off l lb,unchanged f g col off r rb] at h
    exact mul_left_cancel (mul_right_cancel h)
  · refine ⟨l,mid,r,rfl,Or.inr ⟨mb,la,ra,?_⟩⟩
    have turn (u : A→G) (ok : ((l++mid++r).map u).prod=1) :
        ((r++l).map u).prod=((mid.map u).prod)⁻¹ := by
      simp only [List.map_append,List.prod_append] at ok ⊢
      have h := congrArg (fun x => (l.map u).prod⁻¹*x*(r.map u).prod⁻¹) ok
      have eq : (mid.map u).prod=(l.map u).prod⁻¹*(r.map u).prod⁻¹ := by simpa [mul_assoc] using h
      rw [eq,mul_inv_rev,inv_inv,inv_inv]
    rw [turn f one,turn g one',unchanged f g col off mid mb]

#print axioms rule_interval
#print axioms sibling_value
end WellNestedWordProblem.SiblingGap

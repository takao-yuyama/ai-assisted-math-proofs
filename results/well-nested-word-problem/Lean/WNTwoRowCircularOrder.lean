import WNTwoRowSubstitution
import WNBranchSemantics
import Mathlib.Data.List.Rotate

/-! A twice-marked red tuple can start at any cyclic shift of its slots.
Expanding one grammar rule preserves non-alternation, even when the cut
in the word falls between two components of the same child. -/
namespace WellNestedWordProblem.OrderedBranch.TwoRows
open WellNestedMCFG
open WNPlane.Contexts (block)
variable {A B T N:Type}

theorem rotate_flatMap {u v:List A} (r:List.IsRotated u v) (f:A→List B) :
    List.IsRotated (u.flatMap f) (v.flatMap f) := by
  obtain ⟨k,h,rfl⟩ := List.isRotated_iff_mod.mp r
  rw [List.rotate_eq_drop_append_take h,List.flatMap_append]
  have eq := congrArg (List.flatMap f) (List.take_append_drop k u)
  rw [List.flatMap_append] at eq
  rw [←eq]
  exact List.isRotated_append

theorem rotate_no_alternation {u v:List A} (r:List.IsRotated u v) (no:NoAlternation v) : NoAlternation u := by
  intro a b ne alt
  have sub : Relation.Comp List.Sublist List.IsRotated [a,b,a,b] v := ⟨u,alt,r⟩
  rw [←List.comp_isRotated_sublist] at sub
  obtain ⟨w,rot,inside⟩ := sub
  obtain ⟨j,bound,rfl⟩ := List.isRotated_iff_mod.mp rot
  change j≤4 at bound
  have all : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
  rcases all with rfl|rfl|rfl|rfl|rfl <;> first | exact no a b ne inside | exact no b a ne.symm inside | exact no a b ne (by simpa only [show 4=[a,b,a,b].length from rfl,List.rotate_length] using inside)

structure Rows (T:Type) where
  u : List (T⊕ℕ)
  v : List (T⊕ℕ)

def Rows.Ordered (r:Rows T) (n:ℕ) := List.IsRotated ((r.u++r.v).filterMap Sum.getRight?) (List.range n)
def expand (p:Rule T N) (w:List (T⊕ℕ)) := w.flatMap (block (fun t => [Sum.inl t]) p.terms)

private theorem slots_read (p:Rule T N) (f:Symbol T→Option A) (lit:∀t,f (.inl t)=none) (w:List (T⊕ℕ)) :
    (expand p w).filterMap f=(w.filterMap Sum.getRight?).flatMap (fun j => (p.terms.getD j []).filterMap f) := by
  induction w with
  | nil => rfl
  | cons s w ih => cases s with
    | inl t => change ([Sum.inl t]++expand p w).filterMap f=_; simpa [lit,List.filterMap_cons,Sum.getRight?] using ih
    | inr j => change ((p.terms.getD j []++expand p w).filterMap f)=_; rw [List.filterMap_append]; exact congrArg (_++·) ih

theorem rule_order {Γ:Grammar T N} (p:Rule T N) (hp:p∈Γ.rules) (r:Rows T) (ord:r.Ordered (Γ.arity p.head))
    (f:Symbol T→Option A) (lit:∀t,f (.inl t)=none) :
    List.IsRotated ((expand p r.u++expand p r.v).filterMap f) (p.terms.flatten.filterMap f) := by
  have glob : expand p (r.u++r.v)=expand p r.u++expand p r.v := List.flatMap_append
  rw [←glob,slots_read p f lit]
  have idx := rotate_flatMap ord (fun j => (p.terms.getD j []).filterMap f)
  rw [←(Γ.valid p hp).1] at idx
  convert idx using 1
  have eq := congrArg (fun t:Tuple (Symbol T) => t.flatten.filterMap f) (MCFG.map_getD_range p.terms [])
  simpa [List.filterMap_flatten,List.flatMap_def,List.map_map,Function.comp_def] using eq.symm

theorem rule_avoids {Γ:Grammar T N} (wn:Γ.WellNested) (p:Rule T N) (hp:p∈Γ.rules) (r:Rows T)
    (ord:r.Ordered (Γ.arity p.head)) : NoAlternation ((expand p r.u++expand p r.v).filterMap WellNestedWordProblem.SiblingGap.child) := by
  apply rotate_no_alternation (rule_order p hp r ord WellNestedWordProblem.SiblingGap.child (fun _ => rfl))
  have eq := WellNestedWordProblem.SiblingGap.projected p.terms.flatten
  simp only [List.filterMap_map,Function.id_comp] at eq
  rw [eq]; exact (wn p hp).noAlternation

#print axioms rule_avoids
end WellNestedWordProblem.OrderedBranch.TwoRows

import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinSubgraphs
import WellNestedWordProblem.MalnormalSpecialQuotients.SquarePathGroups
import Mathlib.Tactic.Group

/-! Shortest signed words in a right-angled Artin group use
only letters of an induced subgroup whenever their value lies
there. In particular two opposite letters separated entirely
by their link can be deleted, preserving the group value. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical
variable {L:Type} (E:L→L→Prop)
abbrev Word (L:Type):=List (L×Bool)
def letter (d:L×Bool):Artin E:=SquarePaths.signed d.2 d.1
def eval (w:Word L):Artin E:=(w.map (letter E)).prod
@[simp] theorem nil_eval:eval E []=1:=rfl
@[simp] theorem cons_eval (d:L×Bool) (w:Word L):eval E (d::w)=letter E d*eval E w:=rfl
@[simp] theorem app_eval (u v:Word L):eval E (u++v)=eval E u*eval E v:=by simp [eval]
def Minimal (w:Word L):Prop:=∀v:Word L,eval E v=eval E w→w.length≤v.length
noncomputable def select (A:L→Prop) (w:Word L):Word L:=by classical exact w.filter (fun x=>decide (A x.1))

theorem select_eval (A:L→Prop) (w:Word L):eval E (select A w)=Artin.filter A (eval E w):=by
  classical
  induction w with
  | nil=>simp [select]
  | cons d w ih=>
    obtain ⟨a,s⟩:=d
    by_cases keep:A a <;>cases s <;>simp [select,List.filter_cons,keep,letter,SquarePaths.signed,Artin.filter_gen] at ih ⊢ <;>rw [ih]

theorem minimal_subword (p u q:Word L) (h:Minimal E (p++u++q)):Minimal E u:=by
  intro v same
  have small:=h (p++v++q) (by rw [app_eval,app_eval,same,←app_eval,←app_eval])
  simp only [List.length_append] at small;omega

theorem supported (A:L→Prop) (w:Word L) (short:Minimal E w) (member:eval E w∈Artin.inducedSubgroup E A):
    ∀d∈w,A d.1:=by
  classical
  have small:=short (select A w) ((select_eval E A w).trans (Artin.filter_fixes A _ member))
  have same:select A w=w:=by
    apply List.Sublist.eq_of_length (List.filter_sublist ..)
    exact Nat.le_antisymm (List.length_filter_le ..) small
  intro d hd
  have keep:d∈select A w:=by rw [same];exact hd
  exact of_decide_eq_true (List.mem_filter.mp keep).2

def link (a:L) (b:L):Prop:=E a b ∨ E b a

theorem commutes (a:L) (d e:Bool) (b:L) (h:link E a b):Commute (letter E (a,d)) (letter E (b,e)):=by
  have c:Commute (gen E a) (gen E b):=h.elim gen_commute (fun h=>(gen_commute h).symm)
  cases d <;>cases e
  · exact c.inv_inv
  · exact c.inv_left
  · exact c.inv_right
  · exact c

theorem commute_word (a:L) (sg:Bool) (w:Word L) (inside:∀d∈w,link E a d.1):
    Commute (letter E (a,sg)) (eval E w):=by
  induction w with
  | nil=>exact Commute.one_right _
  | cons d w ih=>exact (commutes E a sg d.2 d.1 (inside _ List.mem_cons_self)).mul_right (ih (fun q h=>inside q (List.mem_cons_of_mem _ h)))

theorem signed_inv (a:L) (s:Bool):letter E (a,!s)=(letter E (a,s))⁻¹:=by cases s <;>simp [letter,SquarePaths.signed]

theorem delete_pair (a:L) (sg:Bool) (p w q:Word L) (inside:∀d∈w,link E a d.1):
    eval E (p++(a,sg)::(w++(a,!sg)::q))=eval E (p++w++q):=by
  simp only [app_eval,cons_eval,signed_inv]
  rw [←mul_assoc (letter E (a,sg)),(commute_word E a sg w inside).eq]
  group

theorem no_backtrack (a:L) (sg:Bool) (p w q:Word L)
    (small:Minimal E (p++(a,sg)::(w++(a,!sg)::q)))
    (mem:eval E w∈Artin.inducedSubgroup E (link E a)):False:=by
  have sub:Minimal E w:=by
    apply minimal_subword E (p++[(a,sg)]) w ((a,!sg)::q)
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using small
  have e:=delete_pair E a sg p w q (supported E _ _ sub mem)
  have l:=small (p++w++q) e.symm
  simp only [List.length_append,List.length_cons] at l;omega

#print axioms supported
#print axioms no_backtrack
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords

import WNQuotientSlotTemplate
import ThreeTreeBias
import Mathlib.Data.List.Infix
import Mathlib.Order.Filter.Finite

/-! A gap in any finite power of a fixed word consists of a bounded
left piece, whole periods and a bounded right piece. Thus simultaneous
gaps of bounded number have a cofinal constant choice of all side words. -/
namespace WellNestedWordProblem.Quotient.PeriodicGaps
open Filter
open WellNestedWordProblem.ThreeTree.Grammar (listsUpTo listsUpTo_full)
open WellNestedMCFG (Word)
open scoped Filter
variable {T I : Type}

def repeatWord (r : Word T) (n : Nat) := (List.replicate n r).flatten

@[simp] theorem repeat_zero (r : Word T) : repeatWord r 0=[] := rfl
@[simp] theorem repeat_succ (r : Word T) (n : Nat) : repeatWord r (n+1)=r++repeatWord r n := by
  simp [repeatWord,List.replicate_succ]

theorem pref (r u : Word T) (n : Nat) (ins : u<+:repeatWord r n) :
    ∃m b,u=repeatWord r m++b ∧ b.length≤r.length := by
  induction n generalizing u with
  | zero => have eq : u=[] := List.prefix_nil.mp ins; exact ⟨0,[],by simp [eq],by simp⟩
  | succ n ih =>
    rw [repeat_succ] at ins
    obtain ⟨t,eq⟩ := ins
    rcases List.append_eq_append_iff.mp eq with ⟨x,hx,_⟩|⟨x,hx,ht⟩
    · exact ⟨0,u,by simp,by simp [hx]⟩
    · obtain ⟨m,b,eb,sb⟩ := ih x ⟨t,ht.symm⟩
      exact ⟨m+1,b,by simp [hx,eb,List.append_assoc],sb⟩

theorem gap (r u : Word T) (n : Nat) (within : u<:+:repeatWord r n) :
    ∃a b m,u=a++repeatWord r m++b ∧ a.length≤r.length ∧ b.length≤r.length := by
  induction n generalizing u with
  | zero =>
    have nil : u=[] := List.infix_nil.mp within
    exact ⟨[],[],0,by simp [nil],by simp,by simp⟩
  | succ n ih =>
    rw [repeat_succ,List.infix_append_iff] at within
    rcases within with small|inside|⟨l,s,rfl,left,right⟩
    · exact ⟨u,[],0,by simp,small.length_le,by simp⟩
    · exact ih u inside
    · obtain ⟨m,b,eq,bnd⟩ := pref r s n right
      exact ⟨l,b,m,by simp [eq,List.append_assoc],left.length_le,bnd⟩

structure Side (T : Type) where
  left : Word T
  right : Word T
deriving DecidableEq

def fits (r : Word T) (side : Side T) (n : Nat) (word : Word T) :=
  side.left++repeatWord r n++side.right=word

theorem common [Fintype T] {F : Filter I} (r : Word T) (b : Nat)
    (gaps : I→List (Word T)) (repeats : I→Nat) (selected : I→Prop)
    (hit : ∃ᶠ i in F,selected i ∧ (gaps i).length≤b ∧ ∀w∈gaps i,w<:+:repeatWord r (repeats i)) :
    ∃sides : List (Side T),sides.length≤b ∧ ∃ᶠ i in F,selected i ∧
      List.Forall₂ (fun side word => ∃m,fits r side m word) sides (gaps i) := by
  classical
  let tiny := listsUpTo (Finset.univ : Finset T).toList r.length
  let sideBank := tiny.flatMap (fun a => tiny.map (fun b => Side.mk a b))
  let book := (listsUpTo sideBank b).toFinset
  have single (i : I) (w : Word T) (yes : w<:+:repeatWord r (repeats i)) :
      ∃s∈sideBank,∃m,fits r s m w := by
    obtain ⟨a,b,m,eq,ha,hb⟩ := gap _ _ _ yes
    have ta := listsUpTo_full (Finset.univ : Finset T).toList _ a ha (by simp)
    have tb := listsUpTo_full (Finset.univ : Finset T).toList _ b hb (by simp)
    exact ⟨⟨a,b⟩,List.mem_flatMap.mpr ⟨a,ta,List.mem_map.mpr ⟨b,tb,rfl⟩⟩,m,eq.symm⟩
  have all (i : I) (ws : List (Word T)) (yes : ∀w∈ws,w<:+:repeatWord r (repeats i)) :
      ∃ss : List (Side T),(∀s∈ss,s∈sideBank) ∧ List.Forall₂ (fun s w => ∃m,fits r s m w) ss ws := by
    induction ws with
    | nil => exact ⟨[],by simp,.nil⟩
    | cons w ws ih =>
      obtain ⟨s,hs,m,ok⟩ := single i w (yes w (by simp))
      obtain ⟨ss,hs',tail⟩ := ih (fun v hv=>yes v (by simp [hv]))
      exact ⟨s::ss,by simpa using And.intro hs hs',.cons ⟨m,ok⟩ tail⟩
  have h : ∃ᶠi in F,∃ss∈book,ss.length≤b ∧ selected i ∧ List.Forall₂ (fun side word => ∃m,fits r side m word) ss (gaps i) := by
    apply hit.mono
    intro i hi
    obtain ⟨ss,mem,ready⟩ := all i (gaps i) hi.2.2
    have sz := ready.length_eq.trans_le hi.2.1
    exact ⟨ss,List.mem_toFinset.mpr (listsUpTo_full _ _ _ sz mem),sz,hi.1,ready⟩
  obtain ⟨ss,_,often⟩ := book.frequently_exists.mp h
  exact ⟨ss,(often.exists.choose_spec).1,often.mono (fun _ z => z.2)⟩

#print axioms gap
#print axioms common
end WellNestedWordProblem.Quotient.PeriodicGaps

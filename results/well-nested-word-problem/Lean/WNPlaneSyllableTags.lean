import WNPlaneSyllableTrace
import WNPlaneSyllableRule
import Mathlib.Data.List.Sort
import Mathlib.Data.List.FinRange

/-! Sort and recover the positions of syllables from their endpoint
tags. A forward step labels the last occurrence of a syllable. -/
namespace WNPlane.SyllableTags
open SyllableTrace SyllableRule
variable {A : Type} {m : ℕ}

abbrev Tag (A : Type) (m : ℕ) := A ⊕ Fin m × Bool
def project (s : Fin m→A) : Tag A m→A := Sum.elim id (fun u => s u.1)
def edge : Tag A m→Trace
  | .inl _ => .bad
  | .inr (j,b) => .interval j.val (j.val+b.toNat)
def component : Tag A m→Option (Fin m) := Sum.elim (fun _ => none) (fun u => some u.1)
def ids (w : List (Tag A m)) := w.filterMap component

theorem edge_good (b : Tag A m) : edge b≠.bad → Valid (edge b) := by
  cases b with
  | inl => simp [edge]
  | inr p => obtain ⟨j,z⟩ := p; exact fun _ => Nat.le_add_right _ _

private theorem empty_word {w : List (Tag A m)} (h : word edge w=.empty) : w=[] := by
  cases w with
  | nil => rfl
  | cons t w =>
    change join (edge t) (word edge w)=.empty at h
    cases t with
    | inl => simp [edge] at h
    | inr v =>
      obtain ⟨i,b⟩ := v
      cases eq : word edge w <;> simp [edge,eq,join] at h
      split at h <;> contradiction

theorem readable (s : Fin m→A) {w : List (Tag A m)} {lo hi : ℕ}
    (h : word edge w=.interval lo hi) :
    (ids w).Pairwise (·≤·) ∧ (∀j∈ids w,lo≤j.val) ∧ w.map (project s)=(ids w).map s ∧
      (ids w).length=w.length := by
  induction w generalizing lo hi with
  | nil => contradiction
  | cons t w ih =>
    change join (edge t) (word edge w)=.interval lo hi at h
    cases t with
    | inl => simp [edge] at h
    | inr v =>
      obtain ⟨i,b⟩ := v
      cases e : word edge w with
      | bad => simp [e] at h
      | empty =>
        obtain rfl := empty_word e
        simp only [edge,e,join_empty,Trace.interval.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        simp [ids,component,project]
      | interval j k =>
        simp only [edge,e,join] at h
        split at h
        next bounds =>
          cases h
          obtain ⟨sort,lower,projection,length⟩ := ih e
          have le : ∀x∈ids w,i≤x := by
            intro x hx; have L := lower x hx; change i.val≤x.val; omega
          change (i::ids w).Pairwise _ ∧ (∀x∈i::ids w,i.val≤x.val) ∧ _ ∧ _
          refine ⟨.cons le sort,?_,congrArg (List.cons (s i)) projection,congrArg Nat.succ length⟩
          intro x hx; rcases List.mem_cons.mp hx with rfl|hx
          · rfl
          · exact le _ hx
        next => contradiction

def copies (xs : List (Fin m)) (x : Fin m→ℕ) := xs.flatMap (fun j => List.replicate (x j) j)

theorem count_copies (xs : List (Fin m)) (x : Fin m→ℕ) (j : Fin m) :
    (copies xs x).count j=xs.count j*x j := by
  induction xs with
  | nil => simp [copies]
  | cons a xs ih =>
    change ((List.replicate (x a) a)++copies xs x).count j=_
    rw [List.count_append,ih]
    by_cases h : a=j
    · subst a; simp [Nat.add_mul,Nat.add_comm]
    · simp [List.count_replicate,beq_iff_eq,h]

theorem copies_ordered (x : Fin m→ℕ) : (copies (List.finRange m) x).Pairwise (·≤·) := by
  have go (xs : List (Fin m)) (sorted : xs.Pairwise (·≤·)) : (copies xs x).Pairwise (·≤·) := by
    induction xs with
    | nil => exact .nil
    | cons a l ih =>
      obtain ⟨front,tail⟩ := List.pairwise_cons.mp sorted
      change (List.replicate (x a) a++copies l x).Pairwise _
      refine List.pairwise_append.mpr ⟨?_,ih tail,?_⟩
      · exact List.pairwise_replicate.mpr (Or.inr (le_refl a))
      · intro i hi j hj
        obtain rfl := List.eq_of_mem_replicate hi
        obtain ⟨b,hb,hj⟩ := List.mem_flatMap.mp hj
        obtain rfl := List.eq_of_mem_replicate hj
        exact front _ hb
  apply go
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  simpa using Nat.le_of_lt hij

theorem canonical (ls : List (Fin m)) (ordered : ls.Pairwise (·≤·)) :
    ls=copies (List.finRange m) (fun j => ls.count j) := by
  apply List.Perm.eq_of_pairwise' ordered (copies_ordered _)
  apply List.perm_iff_count.mpr
  intro j
  simp [count_copies,List.count_finRange]

#print axioms canonical
end WNPlane.SyllableTags

import ThreeTreeEvents
import ThreeTreeBias

/-! A concrete witness word over a,b,t and their inverses. An edge with address i
is spelled b^i a^{±N} b^{-i}. Thus the b-height stays in a bounded slab independent of N. -/

namespace WellNestedWordProblem.ThreeTree
namespace Witness
open WellNestedWordProblem.ThreeTree.Scanner WellNestedWordProblem.ThreeTree.Grammar

def unit (e : Event) : Letter :=
  match e.kind with | .down => .a false | .up => .a true | .central => .t (decide (e.tree=3))

def amount (h N : Nat) (e : Event) : Nat :=
  if e.kind=.central then N*(if e.tree=2 then 3^h else 2^h) else N

def level (h : Nat) (e : Event) : Nat := if e.kind=.central then 0 else address h e.tree e.vertex

def spell (h N : Nat) (e : Event) : List Letter :=
  List.replicate (level h e) (.b false) ++ List.replicate (amount h N e) (unit e) ++
    List.replicate (level h e) (.b true)

def word (h N : Nat) : List Letter := (testEvents h).flatMap (spell h N)

theorem unit_flat (e : Event) : shift (unit e)=0 := by cases e with | mk b v k => cases k <;> rfl

theorem height_rep (x : Int) (n : Nat) (a : Letter) : height x (List.replicate n a) = x+(n : Int)*shift a := by
  induction n generalizing x with
  | zero => simp [height]
  | succ n ih =>
    rw [List.replicate_succ, height, ih]
    simp only [Int.natCast_add, Int.cast_ofNat_Int]
    grind

theorem spell_height (x : Int) (h N : Nat) (e : Event) : height x (spell h N e)=x := by
  simp only [spell, height_append, height_rep, unit_flat]
  simp [shift, sign]; omega

theorem level_bound {h : Nat} {e : Event} (he : e∈testEvents h) : level h e≤(addresses h).length := by
  have me : (e.tree,e.vertex)∈addresses h := List.mem_map.mpr ⟨e,he,rfl⟩
  have less := List.idxOf_lt_length_iff.mpr me
  unfold level address
  split <;> omega

def Limits (M : Nat) (x : Int) : List Letter→Prop
  | [] => 0≤x ∧ x≤(M : Int)
  | a::w => (0≤x ∧ x≤(M : Int)) ∧ Limits M (x+shift a) w

theorem limits_append (M : Nat) (x : Int) (u v : List Letter) :
    Limits M x u → Limits M (height x u) v → Limits M x (u++v) := by
  induction u generalizing x with
  | nil => intro _ t; exact t
  | cons a u ih => intro hu hv; exact ⟨hu.1,ih _ hu.2 hv⟩

theorem limits_prefix (M : Nat) (x : Int) (u v : List Letter) (lim : Limits M x (u++v)) :
    0≤height x u ∧ height x u≤(M : Int) := by
  induction u generalizing x with
  | nil => cases v with | nil => exact lim | cons a v => exact lim.1
  | cons a u ih => exact ih _ lim.2

private theorem within_up (M n : Nat) (x : Int) (lo : 0≤x) (hi : x+(n : Int)≤(M : Int)) :
    Limits M x (List.replicate n (.b false)) := by
  induction n generalizing x with
  | zero => simpa [Limits] using And.intro lo hi
  | succ n ih =>
    rw [List.replicate_succ]
    exact ⟨⟨lo,by omega⟩,ih (x+1) (by omega) (by omega)⟩

private theorem within_down (M n : Nat) (x : Int) (lo : (n : Int) ≤ x) (hi : x≤(M : Int)) :
    Limits M x (List.replicate n (.b true)) := by
  induction n generalizing x with
  | zero => simpa [Limits] using And.intro lo hi
  | succ n ih =>
    rw [List.replicate_succ]
    exact ⟨⟨by omega,hi⟩,ih (x-1) (by omega) (by omega)⟩

private theorem within_still (M n : Nat) (x : Int) (a : Letter) (flat : shift a=0)
    (bounds : 0≤x ∧ x≤(M : Int)) : Limits M x (List.replicate n a) := by
  induction n with
  | zero => exact bounds
  | succ n ih =>
    rw [List.replicate_succ]
    exact ⟨bounds,by simpa only [flat,Int.add_zero] using ih⟩

theorem spell_limits {h : Nat} {e : Event} (he : e∈testEvents h) (N : Nat) :
    Limits (addresses h).length 0 (spell h N e) := by
  let i := level h e
  have high : (i : Int) ≤ ((addresses h).length : Int) := Int.ofNat_le.mpr (level_bound he)
  have pos : 0 ≤ (i : Int) := by omega
  have rise : height 0 (List.replicate i (.b false))=(i : Int) := by simp [height_rep,shift,sign]
  have flat := within_still _ (amount h N e) (i : Int) (unit e) (unit_flat e) ⟨pos,high⟩
  have fall := within_down (addresses h).length i (i : Int) (Int.le_refl _) high
  apply limits_append
  · apply limits_append
    · exact within_up _ i 0 (by decide) (by simpa using high)
    · change Limits _ (height 0 (List.replicate i (.b false))) _
      rw [rise]; exact flat
  · change Limits _ (height 0 (List.replicate i (.b false) ++ List.replicate (amount h N e) (unit e))) _
    rw [height_append, rise, height_rep, unit_flat, Int.mul_zero, Int.add_zero]
    exact fall

theorem flat_height (h N : Nat) (l : List Event) (x : Int) : height x (l.flatMap (spell h N))=x := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih => simp [height_append, spell_height, ih]

theorem word_slab (h N : Nat) : Slab (addresses h).length (word h N) := by
  have valid (l : List Event) (all : ∀e∈l, e∈testEvents h) : Limits (addresses h).length 0 (l.flatMap (spell h N)) := by
    induction l with
    | nil => exact ⟨Int.le_refl _,Int.natCast_nonneg _⟩
    | cons a l ih =>
      apply limits_append _ _ (spell h N a)
      · exact spell_limits (all a (by simp)) _
      · rw [spell_height]
        exact ih (fun e he => all e (by simp [he]))
  have lim := valid _ (fun e he => he)
  intro u v eq
  change Limits _ 0 (word h N) at lim
  rw [eq] at lim
  exact limits_prefix _ _ _ _ lim

def leafSum (b : Nat) (f : Vertex→Nat) : Nat→Vertex→Nat
  | 0,v => f v
  | h+1,v => nsum (List.range b) (fun i => leafSum b f h (i::v))

theorem fold_leaves (b h : Nat) (v : Vertex) (f : Vertex→Nat) :
    nsum (events b h v) (fun e => if e.kind=.central then f e.vertex else 0) = leafSum b f h v := by
  induction h generalizing v with
  | zero => simp [events,leafSum]
  | succ h ih =>
    rw [events, nsum_flatMap, leafSum]
    apply nsum_eq
    intro i _
    simp [nsum_append, ih]

theorem central_sum (b h : Nat) (v : Vertex) (n : Nat) :
    nsum (events b h v) (fun e => if e.kind=.central then n else 0) = b^h*n := by
  induction h generalizing v with
  | zero => simp [events]
  | succ h ih =>
    rw [events, nsum_flatMap]
    have each (i : Nat) (_ : i∈List.range b) :
        nsum (branch b h v i) (fun e => if e.kind=.central then n else 0) = b^h*n := by
      simp [branch, nsum_append, ih]
    change nsum (List.range b) (fun i => nsum (branch b h v i) _) = _
    rw [nsum_eq _ each, nsum_const, List.length_range, Nat.pow_succ]
    grind

open MullerSchupp.FreeWordProblem (Signed Balanced)

def invWord (w : List (Signed Bool)) := (w.map MullerSchupp.FreeWordProblem.flip).reverse

private theorem surround (p : List (Signed Bool)) {w : List (Signed Bool)} (good : Balanced w) :
    Balanced (p++w++invWord p) := by
  induction p with
  | nil => simpa [invWord] using good
  | cons a p ih =>
    simpa [invWord, List.append_assoc] using Balanced.wrap a ih

private theorem balanced_flat (l : List α) (f : α→List (Signed Bool)) (good : ∀x∈l,Balanced (f x)) :
    Balanced (l.flatMap f) := by
  induction l with
  | nil => exact .empty
  | cons a l ih => exact .join (good a (by simp)) (ih (fun x hx => good x (by simp [hx])))

private theorem erase_flat (l : List α) (f : α→List Letter) :
    (l.flatMap f).filterMap freeLetter = l.flatMap (fun x => (f x).filterMap freeLetter) := by
  induction l with | nil => rfl | cons a l ih => simp [ih]

private theorem free_rep {a : Letter} {t : Signed Bool} (hit : freeLetter a=some t) (n : Nat) :
    (List.replicate n a).filterMap freeLetter=List.replicate n t := by
  induction n with | zero => rfl | succ n ih => simp [List.replicate_succ,hit,ih]

private theorem no_free_rep (s : Bool) (n : Nat) : (List.replicate n (.t s)).filterMap freeLetter=[] := by
  induction n with | zero => rfl | succ n ih => simp [List.replicate_succ,freeLetter]

theorem reverse_edge (h N b : Nat) (v : Vertex) :
    (spell h N ⟨b,v,.up⟩).filterMap freeLetter = invWord ((spell h N ⟨b,v,.down⟩).filterMap freeLetter) := by
  simp only [spell, level, amount, unit, reduceCtorEq, ite_false, List.filterMap_append,
    free_rep (a := .b false) (t := (true,false)) rfl, free_rep (a := .b true) (t := (true,true)) rfl,
    free_rep (a := .a false) (t := (false,false)) rfl, free_rep (a := .a true) (t := (false,true)) rfl]
  simp [invWord, MullerSchupp.FreeWordProblem.flip, List.append_assoc]

theorem free_contour (H N b h : Nat) (v : Vertex) : Balanced (((events b h v).flatMap (spell H N)).filterMap freeLetter) := by
  rw [erase_flat]
  induction h generalizing v with
  | zero => simp [events,spell,level,amount,unit,no_free_rep]; exact .empty
  | succ h ih =>
    rw [events, List.flatMap_assoc]
    apply balanced_flat
    intro i _
    change Balanced (((spell H N ⟨b,i::v,.down⟩).filterMap freeLetter) ++
      ((events b h (i::v) ++ [(⟨b,i::v,.up⟩ : Event)]).flatMap (fun e => (spell H N e).filterMap freeLetter)))
    simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,reverse_edge]
    simpa [List.append_assoc] using surround ((spell H N ⟨b,i::v,.down⟩).filterMap freeLetter) (ih (i::v))

end Witness
end WellNestedWordProblem.ThreeTree

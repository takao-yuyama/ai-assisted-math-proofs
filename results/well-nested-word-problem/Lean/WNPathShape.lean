import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Nodup
import Mathlib.Algebra.Group.Defs

/-! Finite monoid of linear slot substitutions. In an idempotent shape
every nonconstant output contains its own input exactly once, and its other
inputs belong to constant outputs. -/
namespace WellNestedWordProblem.PathShape

structure Shape (I : Type) where
  slots : I→List I
  linear (L : List I) : L.Nodup → (L.flatMap slots).Nodup

variable {I : Type}

@[ext] theorem Shape.ext {a b : Shape I} (h : ∀ i,a.slots i=b.slots i) : a=b := by
  cases a; cases b; congr; exact funext h

theorem no_repeat (a : Shape I) (i : I) : (a.slots i).Nodup := by
  simpa using a.linear [i] (by simp)

instance instFiniteShapeOfFintype [Fintype I] : Finite (Shape I) := by
  classical
  let code (a : Shape I) (i : I) : {l : List I // l.Nodup} := ⟨a.slots i,no_repeat a i⟩
  exact Finite.of_injective code (fun a b h => Shape.ext (fun i => congrArg Subtype.val (congrFun h i)))

instance instMonoidShape : Monoid (Shape I) where
  one := ⟨fun i => [i],by simp⟩
  mul a b := ⟨fun i => (a.slots i).flatMap b.slots,fun L h => by
    rw [←List.flatMap_assoc]; exact b.linear _ (a.linear _ h)⟩
  one_mul a := Shape.ext (fun i => by change [i].flatMap a.slots=a.slots i; simp)
  mul_one a := Shape.ext (fun i => by change (a.slots i).flatMap (fun j => [j])=a.slots i; simp)
  mul_assoc a b c := Shape.ext (fun i => List.flatMap_assoc ..)

theorem unique_output (a : Shape I) {i j k : I} (hi : k∈a.slots i) (hj : k∈a.slots j) : i=j := by
  classical
  by_contra ne
  have good := a.linear [i,j] (by simp [ne])
  have nd : (a.slots i++a.slots j).Nodup := by simpa using good
  exact (List.nodup_append.mp nd).2.2 k hi k hj rfl

private theorem erase_slot {a : Shape I} (idem : a*a=a) {j i : I} (inside : i∈a.slots j)
    (ne : i≠j) : a.slots i=[] := by
  by_contra nonempty
  obtain ⟨k,hk⟩ := List.exists_mem_of_ne_nil _ nonempty
  have h : k∈(a.slots j).flatMap a.slots := List.mem_flatMap.mpr ⟨i,inside,hk⟩
  have eq : (a.slots j).flatMap a.slots=a.slots j := congrArg (fun z : Shape I => z.slots j) idem
  exact ne (unique_output a hk (eq ▸ h))

theorem idempotent_slot {a : Shape I} (idem : a*a=a) (j : I) (active : a.slots j≠[]) :
    ∃ pre post : List I, a.slots j=pre++[j]++post ∧ j∉pre ∧ j∉post ∧
      ∀ i∈pre++post, a.slots i=[] := by
  classical
  have h : j∈a.slots j := by
    obtain ⟨k,hk⟩ := List.exists_mem_of_ne_nil _ active
    have eq : (a.slots j).flatMap a.slots=a.slots j := congrArg (fun z : Shape I => z.slots j) idem
    obtain ⟨i,hi,ik⟩ := List.mem_flatMap.mp (eq.symm ▸ hk)
    have same := unique_output a ik hk
    simpa [same] using hi
  obtain ⟨pre,post,split⟩ := List.append_of_mem h
  have nd := no_repeat a j
  rw [split] at nd
  have front : j∉pre := by
    intro mem; exact (List.nodup_append.mp nd).2.2 j mem j (by simp) rfl
  have back : j∉post := (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1
  refine ⟨pre,post,by simpa using split,front,back,?_⟩
  intro i hi
  have ne : i≠j := by rintro rfl; rcases List.mem_append.mp hi with g|g; exact front g; exact back g
  exact erase_slot idem (by rw [split]; simpa [ne] using hi) ne

#print axioms idempotent_slot
end WellNestedWordProblem.PathShape

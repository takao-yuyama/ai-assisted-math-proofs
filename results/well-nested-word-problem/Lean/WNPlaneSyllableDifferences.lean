import WNPlaneSyllablePumping
import WNPlaneCyclicRows
import WNPlaneInactiveLength

/-! Move the fixed powers of a pumped group word to the right.
The remaining factors are the positive increments at their original
prefixes, even when some syllables have no increment. -/
namespace WNPlane.ShortCoset
open MullerSchupp.ParentCosets (conj)
open MullerSchupp.GrammarDifferences (read)
open SyllableTags
attribute [local instance] WNPlane.projectInstance
variable {G A I : Type} [Group G] {m : ℕ}

def partialProduct (u : Fin m→G) (n : ℕ) := (((List.finRange m).take n).map u).prod

theorem partial_step (u : Fin m→G) (j : Fin m) :
    partialProduct u (j.val+1)=partialProduct u j.val * u j := by
  unfold partialProduct
  rw [List.take_succ_eq_append_getElem (by simp)]
  simp

theorem partial_all (u : Fin m→G) : partialProduct u m=((List.finRange m).map u).prod := by
  unfold partialProduct
  rw [List.take_of_length_le (by simp)]

def groupIncrement (a : Fin m→G) (x e : Fin m→ℕ) (j : Fin m) :=
  conj (partialProduct (fun i => a i ^ x i) j.val) (a j ^ e j)

theorem difference_product (a : Fin m→G) (x e : Fin m→ℕ) (n : ℕ) :
    ∀ k : ℕ, k ≤ m → partialProduct (fun j => a j^(x j+n*e j)) k=
      partialProduct (fun j => groupIncrement a x e j ^ n) k * partialProduct (fun j => a j ^ x j) k := by
  intro k
  induction k with
  | zero => simp [partialProduct]
  | succ k ih =>
    intro hk
    let j : Fin m := ⟨k,by omega⟩
    rw [partial_step _ j,partial_step _ j,partial_step _ j,ih (by omega)]
    let P := partialProduct (fun i => a i ^ x i) k
    have z : groupIncrement a x e j ^ n=conj P (a j ^ (n*e j)) := by
      change (conj P (a j ^ e j)) ^ n=conj P (a j ^ (n*e j))
      rw [←natPow_project,←MullerSchupp.ParentCosets.conj_pow,natPow_project,←pow_mul,Nat.mul_comm (e j) n]
    rw [z,pow_add]
    change _ * P * (a j ^ x j * a j ^ (n*e j)) = _ * (P*_*P⁻¹) * (P*a j ^ x j)
    rw [((Commute.refl (a j)).pow_pow (x j) (n*e j)).eq]
    group
    rfl

theorem read_eval (v : A→G) (w : List A) : read v w=(w.map v).prod := by
  induction w with | nil => rfl | cons a w ih => exact congrArg (v a * ·) ih

theorem read_blocks (v : A→G) (s : Fin m→A) (x : Fin m→ℕ) :
    read v (blocks s x)=((List.finRange m).map (fun j => v (s j)^x j)).prod := by
  rw [read_eval]
  unfold blocks copies
  generalize List.finRange m = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons,List.map_append,List.map_replicate,List.prod_append,
      List.prod_replicate,List.map_cons,List.prod_cons,ih]

theorem pumped_active (a : Fin m→G) (x e : Fin m→ℕ)
    (base : ((List.finRange m).map (fun j => a j^x j)).prod=1)
    (pump : ∀n:ℕ,((List.finRange m).map (fun j => a j^(x j+n*e j))).prod=1) :
    ∀n:ℕ,pure ((active e).map (groupIncrement a x e)) n=1 := by
  intro n
  have eq := difference_product a x e n m le_rfl
  rw [partial_all,partial_all,partial_all,base,pump,mul_one] at eq
  rw [pure_product,List.map_map]
  refine Eq.trans ?_ eq.symm
  have ignore (l : List (Fin m)) :
      ((l.filter (fun i => decide (0<e i))).map (fun j => groupIncrement a x e j ^ n)).prod=
        (l.map (fun j => groupIncrement a x e j ^ n)).prod := by
    induction l with
    | nil => rfl
    | cons a' l ih =>
      by_cases pos : 0<e a'
      · simp [pos,ih]
      · have zero : e a'=0 := by omega
        have one : groupIncrement a x e a'=1 := by
          unfold groupIncrement; rw [zero,pow_zero]; exact MullerSchupp.ParentCosets.conj_one _
        simp [pos,one,ih]
  exact ignore _

#print axioms pumped_active
end WNPlane.ShortCoset

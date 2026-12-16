import WNPlaneFreeEmbedding
import WNPlaneAxisOrbits

/-! Read the powers of a product followed by a finite-order element
along the finite conjugation orbit of two chosen directions. -/
namespace WNPlane.FreeLift
open MullerSchupp.ParentCosets (Related InfiniteOrder)
open Axes (push)
open WellNestedWordProblem.PowerRays (separated)
attribute [local instance] WNPlane.projectInstance
variable {G:Type} [Group G]

def orbitWord (h a b:G) (N:ℕ) (g:G) : ℕ→List G
  | 0 => []
  | n+1 => (push g a)^N :: (push g b)^N :: orbitWord h a b N (g*h) n

theorem join_word (h a b:G) (N n m:ℕ) (g:G) :
    orbitWord h a b N g n ++orbitWord h a b N (g*h^n) m=orbitWord h a b N g (n+m) := by
  induction n generalizing g with
  | zero => simp [orbitWord]
  | succ n ih =>
    simp only [orbitWord,List.cons_append,Nat.succ_add]
    rw [show g*h^(n+1)=(g*h)*h^n by rw [pow_succ',mul_assoc],ih]

theorem end_product (h a b:G) (N n:ℕ) (g:G) :
    (orbitWord h a b N g n).prod*(g*h^n)=g*(a^N*b^N*h)^n := by
  induction n generalizing g with
  | zero => simp [orbitWord]
  | succ n ih =>
    simp only [orbitWord,List.prod_cons]
    rw [show g*h^(n+1)=(g*h)*h^n by rw [pow_succ',mul_assoc],mul_assoc,mul_assoc,ih]
    rw [pow_succ' (a^N*b^N*h)]
    have pg (t:G) : push g t^N=g*t^N*g⁻¹ := (map_pow (MulAut.conj g).toMonoidHom t N).symm
    simp only [pg,mul_assoc,inv_mul_cancel_left]

theorem raw_power_relation (a:G) {n:ℕ} (pos:0<n) : Related (a^n) a := by
  simpa only [natPow_project] using WellNestedWordProblem.PowerRays.related_power a pos

private theorem apart_pow {g a b:G} {n:ℕ} (pos:0<n) (ne:¬Related a b) :
    ¬Related ((push g a)^n) ((push g b)^n) := by
  intro rel
  have same := MullerSchupp.ParentCosets.related_trans (MullerSchupp.ParentCosets.related_symm (raw_power_relation _ pos))
    (MullerSchupp.ParentCosets.related_trans rel (raw_power_relation _ pos))
  have back := Axes.push_related g⁻¹ same
  exact ne (by simpa only [Axes.push_push,inv_mul_cancel,Axes.push_one] using back)

theorem separated_word (h a b:G) (N:ℕ) (pos:0<N) (ab:¬Related a b) (ba:¬Related b (push h a))
    (g:G) (n:ℕ) : separated (orbitWord h a b N g n) := by
  induction n generalizing g with
  | zero => trivial
  | succ n ih =>
    refine ⟨apart_pow pos ab,?_⟩
    cases n with
    | zero => trivial
    | succ n =>
      refine ⟨?_,ih (g*h)⟩
      rw [←Axes.push_push]
      exact apart_pow pos ba

theorem letters (h a b:G) (N n k:ℕ) (g:G) (mem:g∈orbitWord h a b N (h^k) n) :
    ∃t:ℕ,g=(push (h^t) a)^N ∨ g=(push (h^t) b)^N := by
  induction n generalizing k with
  | zero => simp [orbitWord] at mem
  | succ n ih =>
    rcases List.mem_cons.mp mem with rfl|t
    · exact ⟨k,Or.inl rfl⟩
    rcases List.mem_cons.mp t with rfl|tail
    · exact ⟨k,Or.inr rfl⟩
    · exact ih (k+1) (by simpa only [pow_succ] using tail)

#print axioms separated_word
end WNPlane.FreeLift

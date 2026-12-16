import WNGeometryReducedBetween
import WNGeometryNormalizeSyllables

/-! Write a reduced mixed product as an indexed sequence of
alternating factors, retaining its two outer factors. -/
namespace WellNestedWordProblem.Geometry.Quasiconvex

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Amalgam
variable {G T : Type} [GroupLaw G] {ev : T → G}
attribute [local instance] Electric.Combing.toGroup

def factorCons (x : G) (f : ℕ → G) : ℕ → G
  | 0 => x
  | i+1 => f i

theorem ordered_prefix_cons (x : G) (f : ℕ → G) (n : ℕ) :
    orderedPrefix (factorCons x f) (n+1) = x*orderedPrefix f n := by
  induction n with
  | zero => simp only [orderedPrefix,factorCons,one_mul,mul_one]
  | succ i ih => rw [orderedPrefix,ih,orderedPrefix,factorCons,mul_assoc]

theorem ordered_prefix_congr {f h : ℕ → G} {n : ℕ} (agree : ∀ i < n, f i=h i) :
    orderedPrefix f n=orderedPrefix h n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [orderedPrefix,orderedPrefix,ih (fun i hi => agree i (by omega)),agree n (by omega)]

private def interleaved {A B : Subgroup G} : List (B×A) → ℕ → G
  | [] => fun _ => 1
  | p::w => factorCons p.1.val (factorCons p.2.val (interleaved w))

private theorem interleaved_prefix {A B : Subgroup G} (w : List (B×A)) :
    orderedPrefix (interleaved w) (2*w.length) = written B A B.subtype A.subtype w := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    rw [List.length_cons,show 2*(w.length+1)=(2*w.length+1)+1 by omega]
    rw [interleaved,ordered_prefix_cons,ordered_prefix_cons,ih,written_cons]
    exact (mul_assoc _ _ _).symm

private theorem interleaved_mem {A B : Subgroup G} {w : List (B×A)} (i : ℕ) (hi : i < 2*w.length) :
    ∃ p ∈ w, interleaved w i = if i%2=0 then p.1.val else p.2.val := by
  induction w generalizing i with
  | nil => simp at hi
  | cons p w ih =>
    rcases i with _|⟨_|i⟩
    · exact ⟨p,List.mem_cons_self,by simp [interleaved,factorCons]⟩
    · exact ⟨p,List.mem_cons_self,by simp [interleaved,factorCons]⟩
    · have bound : i < 2*w.length := by rw [List.length_cons] at hi; omega
      obtain ⟨q,hq,read⟩ := ih i bound
      refine ⟨q,List.mem_cons_of_mem _ hq,?_⟩
      change interleaved w i = if (i+1+1)%2=0 then q.1.val else q.2.val
      rw [show (i+1+1)%2=i%2 by omega]
      exact read

/-- Indexed factors of a reduced product through the two refined
subgroups, from one outer subgroup to the other. -/
theorem between_factors (A B U V : Subgroup G) (aIn : A≤U) (bIn : B≤V)
    {g : G} (spell : ∃ a ∈ U, ∃ b ∈ V, ∃ z : (A ⊔ B : Subgroup G), a*z.val*b=g) :
    ∃ (l : ℕ) (f : ℕ → G),
      orderedPrefix f (2*l+2)=g ∧ f 0∈U ∧ f (2*l+1)∈V ∧
      ∀ i, 0 < i → i+1 < 2*l+2 →
        if i%2=0 then f i∈A ∧ f i∉B else f i∈B ∧ f i∉A := by
  classical
  obtain ⟨a,b,w,read,red⟩ := reduced_between A B U V aIn bIn spell
  let middle (i : ℕ) := if i=2*w.length then b.val else interleaved w i
  let f := factorCons a.val middle
  have pre : orderedPrefix middle (2*w.length)=written B A B.subtype A.subtype w := by
    rw [←interleaved_prefix w]
    exact ordered_prefix_congr (fun i hi => by simp [middle,ne_of_lt hi])
  have atEnd : middle (2*w.length)=b.val := by simp [middle]
  refine ⟨w.length,f,?_,a.property,?_,?_⟩
  · change orderedPrefix (factorCons a.val middle) ((2*w.length+1)+1)=g
    rw [ordered_prefix_cons,orderedPrefix,pre,atEnd,←mul_assoc]
    exact read
  · change middle (2*w.length) ∈ V
    rw [atEnd]
    exact b.property
  · intro i positive before
    cases i with
    | zero => omega
    | succ j =>
      have hj : j<2*w.length := by omega
      have step : f (j+1)=interleaved w j := by
        change middle j=interleaved w j
        simp [middle,ne_of_lt hj]
      rw [step]
      obtain ⟨p,mem,eq⟩ := interleaved_mem j hj
      have exclude := red p mem
      rw [eq]
      by_cases even : j%2=0
      · have odd : (j+1)%2≠0 := by omega
        simp only [even,odd,ite_true,ite_false]
        exact ⟨p.1.property,exclude.1⟩
      · have odd : (j+1)%2=0 := by omega
        simp only [even,odd,ite_true,ite_false]
        exact ⟨p.2.property,exclude.2⟩

end WellNestedWordProblem.Geometry.Quasiconvex

#print axioms WellNestedWordProblem.Geometry.Quasiconvex.between_factors

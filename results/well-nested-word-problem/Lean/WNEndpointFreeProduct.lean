import WNEndpointArcs
import Mathlib.GroupTheory.CoprodI

/-! In the free-product tree, every factor touched at a vertex by a
segment occurs in every spelling of that segment. The direction seen from
x is the last factor of the reduced word for the inverse path back to x. -/
namespace WellNestedWordProblem.EndpointFreeProduct
open Monoid.CoprodI WellNestedWordProblem.EndpointArcs
variable {K I : Type} {M : K→Type} [∀k,Group (M k)]

def lastFactor (w : Word M) : Option K := w.toList.getLast?.map Sigma.fst

private theorem rcons_other [∀k,DecidableEq (M k)] {i j : K} (ne : j≠i) (p : Word.Pair M j) :
    lastFactor (Word.rcons p)=some i ↔ lastFactor p.tail=some i := by
  unfold Word.rcons
  split
  · rfl
  · simp only [lastFactor,Word.cons_toList]
    cases eq : p.tail.toList with
    | nil => simp [ne]
    | cons a l => rfl

noncomputable def direction (x s : Monoid.CoprodI M) : Option K := by
  classical
  exact lastFactor (Word.equiv (s⁻¹*x))

theorem letter_other (x s : Monoid.CoprodI M) {i j : K} (ne : j≠i) (a : M j) :
    direction x (s*of a)=some i ↔ direction x s=some i := by
  classical
  unfold direction
  rw [mul_inv_rev,←map_inv,mul_assoc]
  let w : Word M := Word.equiv (s⁻¹*x)
  change lastFactor ((of a⁻¹*(s⁻¹*x)) • (Word.empty : Word M))=some i ↔ lastFactor w=some i
  rw [mul_smul]
  change lastFactor (of a⁻¹ • w)=some i ↔ _
  rw [Word.of_smul_def]
  refine (rcons_other ne _).trans ?_
  have eq := rcons_other ne (Word.equivPair j w)
  simpa only [←Word.equivPair_symm,Equiv.symm_apply_apply] using eq.symm

def spelling (l : List ((j : K) × M j)) : Monoid.CoprodI M := (l.map (fun z => of z.2)).prod

theorem no_crossing (x s : Monoid.CoprodI M) (i : K) (l : List ((j : K) × M j))
    (absent : i∉l.map Sigma.fst) :
    direction x (s*spelling l)=some i ↔ direction x s=some i := by
  induction l generalizing s with
  | nil => simp [spelling]
  | cons z l ih =>
    rcases z with ⟨j,a⟩
    have ne : j≠i := fun e => absent (by simp [e])
    have rest : i∉l.map Sigma.fst := fun h => absent (List.mem_cons_of_mem _ h)
    change direction x (s*(of a*spelling l))=some i ↔ _
    rw [←mul_assoc]
    exact (ih (s*of a) rest).trans (letter_other x s ne a)

theorem direction_none (x s : Monoid.CoprodI M) : direction x s=none ↔ s=x := by
  classical
  let w : Word M := Word.equiv (s⁻¹*x)
  have eq : direction x s=none ↔ w.toList=[] := by simp [direction,w,lastFactor]
  rw [eq]
  constructor
  · intro h
    have emp : w=Word.empty := Word.ext h
    have unit : s⁻¹*x=1 := by
      have repr : w.prod=s⁻¹*x := Word.equiv.symm_apply_apply _
      exact repr.symm.trans ((congrArg Word.prod emp).trans Word.prod_empty)
    exact (inv_mul_eq_one.mp unit)
  · rintro rfl
    simp [w,Word.equiv,Word.empty]

theorem touched_letter (s t : I→Monoid.CoprodI M) (word : I→List ((j:K) × M j))
    (path : ∀i,s i*spelling (word i)=t i) (x : Monoid.CoprodI M) {i b}
    (touch : Touch s t direction x i b) :
    ∃j,b=some j ∧ j∈(word i).map Sigma.fst := by
  have crossing (z : I) (j : K) (mismatch : ¬(direction x (t z)=some j ↔ direction x (s z)=some j)) :
      j∈(word z).map Sigma.fst := by
    by_contra missing
    exact mismatch ((path z) ▸ no_crossing x (s z) j (word z) missing)
  cases touch with
  | start hs ht =>
    obtain ⟨j,eq⟩ := Option.ne_none_iff_exists'.mp (fun h => ht ((direction_none x _).mp h))
    have empty := (direction_none x _).mpr hs
    exact ⟨j,eq,crossing _ j (fun iff => by simpa [empty] using iff.mp eq)⟩
  | finish hs ht =>
    obtain ⟨j,eq⟩ := Option.ne_none_iff_exists'.mp (fun h => hs ((direction_none x _).mp h))
    have empty := (direction_none x _).mpr ht
    exact ⟨j,eq,crossing _ j (fun iff => by simpa [empty] using iff.mpr eq)⟩
  | enter hs ht ne =>
    obtain ⟨j,eq⟩ := Option.ne_none_iff_exists'.mp (fun h => hs ((direction_none x _).mp h))
    exact ⟨j,eq,crossing _ j (fun iff => ne (eq.trans (iff.mpr eq).symm))⟩
  | leave hs ht ne =>
    obtain ⟨j,eq⟩ := Option.ne_none_iff_exists'.mp (fun h => ht ((direction_none x _).mp h))
    exact ⟨j,eq,crossing _ j (fun iff => ne ((iff.mp eq).trans eq.symm))⟩

#print axioms no_crossing
#print axioms touched_letter
end WellNestedWordProblem.EndpointFreeProduct

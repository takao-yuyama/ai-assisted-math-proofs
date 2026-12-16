import WellNestedWordProblem.MalnormalSpecialQuotients.ParametrizedCollarConcatenation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Joining points on a finite chain of convex pieces can be
chosen to minimize the total length. Each individual joint
then minimizes the two incident geodesic legs. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge
open scoped BigOperators
noncomputable section

variable {V : Type} {D : Distance V}

def lengthThrough (D : Distance V) (n : ℕ) (p : ℕ→V) :=
  ∑ i∈Finset.range n,D.d (p i) (p (i+1))

def RunsThrough (U : ℕ→Set V) (n : ℕ) (first last : V) (p : ℕ→V) : Prop :=
  p 0=first ∧ p n=last ∧ ∀ i<n,p i∈U i ∧ p (i+1)∈U i

theorem minimizing_joints_through_pieces (U : ℕ→Set V) (n : ℕ) (first last : V)
    (route : ∃ p,RunsThrough U n first last p) :
    ∃ p,RunsThrough U n first last p ∧
      (∀ q,RunsThrough U n first last q → lengthThrough D n p≤lengthThrough D n q) ∧
      ∀ i,i+1<n → ∀ z∈U i∩U (i+1),
        D.d (p i) (p (i+1))+D.d (p (i+1)) (p (i+2))≤D.d (p i) z+D.d z (p (i+2)) := by
  classical
  have feasible : ∃ k : ℕ,∃ p,RunsThrough U n first last p ∧ lengthThrough D n p=k := by
    obtain ⟨p,read⟩ := route
    exact ⟨_,p,read,rfl⟩
  obtain ⟨p,read,len⟩ := Nat.find_spec feasible
  have minimum (q : ℕ→V) (there : RunsThrough U n first last q) :
      lengthThrough D n p≤lengthThrough D n q := by
    rw [len]
    exact Nat.find_min' feasible ⟨q,there,rfl⟩
  refine ⟨p,read,minimum,?_⟩
  intro i hi z neither
  let q (j : ℕ) := if j=i+1 then z else p j
  have only (j : ℕ) (elsewhere : j≠i+1) : q j=p j := ite_eq_right elsewhere
  have at_ : q (i+1)=z := ite_eq_left rfl
  have allowed : RunsThrough U n first last q := by
    refine ⟨(only _ (by omega)).trans read.1,(only _ (by omega)).trans read.2.1,?_⟩
    intro j hj
    obtain ⟨start,finish⟩ := read.2.2 j hj
    by_cases equal : j=i+1
    · subst j
      rw [at_,only _ (by omega)]
      exact ⟨neither.2,finish⟩
    · rw [only _ equal]
      by_cases prior : j=i
      · subst j
        rw [at_]
        exact ⟨start,neither.1⟩
      · rw [only _ (by omega)]
        exact ⟨start,finish⟩
  have opt := minimum q allowed
  unfold lengthThrough at opt
  let pool := Finset.range n
  have old : i∈pool := Finset.mem_range.mpr (by omega)
  have next : i+1∈pool.erase i := Finset.mem_erase.mpr ⟨by omega,Finset.mem_range.mpr hi⟩
  have distanceEq :
      ∑ j∈(pool.erase i).erase (i+1),D.d (p j) (p (j+1))=
        ∑ j∈(pool.erase i).erase (i+1),D.d (q j) (q (j+1)) := by
    apply Finset.sum_congr rfl
    intro j hj
    have p₁ := (Finset.mem_erase.mp hj).1
    have p₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    rw [only _ p₁,only _ (by omega)]
  change (∑ j∈pool,D.d (p j) (p (j+1)))≤∑ j∈pool,D.d (q j) (q (j+1)) at opt
  have expand (f : ℕ→ℕ) :
      (∑ j∈pool,f j)=(∑ j∈(pool.erase i).erase (i+1),f j)+f (i+1)+f i := by
    exact (Finset.sum_erase_add pool f old).symm.trans
      (congrArg (·+f i) (Finset.sum_erase_add (pool.erase i) f next).symm)
  rw [expand (fun j=>D.d (p j) (p (j+1))),expand (fun j=>D.d (q j) (q (j+1))),
    distanceEq,at_,only i (by omega),only (i+1+1) (by omega)] at opt
  simp only [show i+1+1=i+2 by omega] at opt
  omega

theorem routes_through_pieces_exist (U : ℕ→Set V) (n : ℕ) {x y : V}
    (first : x∈U 0) (last : y∈U n)
    (interfaces : ∀ i<n,(U i∩U (i+1)).Nonempty) :
    ∃ p,RunsThrough U (n+1) x y p := by
  classical
  have atInterface (i : ℕ) : ∃ v : V,i<n → v∈U i∩U (i+1) := by
    by_cases h : i<n
    · obtain ⟨v,mem⟩ := interfaces i h
      exact ⟨v,fun _=>mem⟩
    · exact ⟨x,fun no=>False.elim (h no)⟩
  choose mid within using atInterface
  let p (i : ℕ) := if i=0 then x else if i=n+1 then y else mid (i-1)
  refine ⟨p,by simp [p],by simp [p],?_⟩
  intro i hi
  constructor
  · by_cases zero : i=0
    · simpa [p,zero] using first
    have prev := (within (i-1) (by omega)).2
    rw [show i-1+1=i by omega] at prev
    simpa [p,zero,show i≠n+1 by omega] using prev
  · by_cases finished : i=n
    · simpa [p,finished] using last
    have next := (within i (by omega)).1
    simpa [p,finished] using next

end
end WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts.minimizing_joints_through_pieces

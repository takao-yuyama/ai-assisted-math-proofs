import WellNestedWordProblem.MalnormalSpecialQuotients.GateBridgeBounds
import WNGeometryBrokenGeodesic

/-! Choose crossing points between consecutive convex pieces by
minimizing total length. Medians eliminate every corner defect. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore
open scoped BigOperators
noncomputable section

variable {V : Type} {D : Distance V}

def HasMedians (D : Distance V) : Prop :=
  ∀ x y z : V, ∃ m : V, D.d x m+D.d m y=D.d x y ∧
    D.d y m+D.d m z=D.d y z ∧ D.d z m+D.d m x=D.d z x

theorem median_joins_convex_pieces (medians : HasMedians D) {A B : Set V}
    (convA : Convex D A) (convB : Convex D B) {x y w : V} (hx : x∈A)
    (hy : y∈B) (hwA : w∈A) (hwB : w∈B) :
    ∃ p∈A∩B, D.d x p+D.d p y=D.d x y := by
  obtain ⟨p,between,b2,b3⟩ := medians x y w
  exact ⟨p,⟨convA w hwA x hx p b3,convB y hy w hwB p b2⟩,between⟩

def ChainPlacement (Y : ℕ→Set V) (n : ℕ) (x y : V) (p : ℕ→V) : Prop :=
  p 0=x ∧ p n=y ∧ ∀ i<n, p i∈Y i ∧ p (i+1)∈Y i

def chainLength (D : Distance V) (p : ℕ→V) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, D.d (p i) (p (i+1))

theorem chain_placement_exists (Y : ℕ→Set V) {n : ℕ} (positive : 0<n)
    {x y : V} (start : x∈Y 0) (finish : y∈Y (n-1))
    (meet : ∀ i, i+1<n → (Y i∩Y (i+1)).Nonempty) :
    ∃ p, ChainPlacement Y n x y p := by
  classical
  let p (i : ℕ) :=
    if i=0 then x else if h : 0 < i ∧ i < n then (meet (i-1) (by omega)).choose else y
  refine ⟨p,by simp [p],by simp [p,show n≠0 by omega],?_⟩
  intro i hi
  constructor
  · by_cases atStart : i=0
    · subst i; simpa [p] using start
    · have h : 0 < i ∧ i < n := ⟨by omega,hi⟩
      let v := (meet (i-1) (by omega)).choose
      have inLast : v∈Y (i-1+1) := (meet (i-1) (by omega)).choose_spec.2
      have check : v∈Y i :=
        (congrArg (fun j => v∈Y j) (show i-1+1=i by omega)).mp inLast
      simpa only [p,ite_eq_right atStart,dite_eq_left h] using check
  · by_cases atEnd : i+1=n
    · have eq : i=n-1 := by omega
      have point : p (i+1)=y := by simp [p,show ¬ i+1<n by omega]
      rw [point,eq]
      exact finish
    · have h : 0 < i+1 ∧ i+1 < n := by omega
      rw [show p (i+1)=(meet i (by omega)).choose by simp [p,h]]
      exact (meet i (by omega)).choose_spec.1

private theorem shortened_replacement {Y : ℕ→Set V} {n : ℕ} {x y : V}
    {p : ℕ→V} (old : ChainPlacement Y n x y p) (i : ℕ) (within : i+2≤n)
    {v : V} (same : v∈Y i∩Y (i+1))
    (short : D.d (p i) v+D.d v (p (i+2)) < D.d (p i) (p (i+1))+D.d (p (i+1)) (p (i+2))) :
    ∃ q, ChainPlacement Y n x y q ∧ chainLength D q n < chainLength D p n := by
  classical
  let q (j : ℕ) := if j=i+1 then v else p j
  have zero : q 0=p 0 := by simp [q]
  have en : q n=p n := by simp [q,show n≠i+1 by omega]
  have before : q i=p i := by simp [q]
  have common : q (i+1)=v := by simp [q]
  have after : q (i+2)=p (i+2) := by simp [q]
  have placement : ChainPlacement Y n x y q := by
    refine ⟨zero.trans old.1,en.trans old.2.1,?_⟩
    intro j hj
    have ok := old.2.2 j hj
    by_cases j1 : j=i
    · subst j
      exact ⟨before.symm ▸ ok.1,common.symm ▸ same.1⟩
    by_cases j2 : j=i+1
    · subst j
      exact ⟨common.symm ▸ same.2,after.symm ▸ ok.2⟩
    simpa only [q,ite_eq_right j2,ite_eq_right (show j+1≠i+1 by omega)] using ok
  refine ⟨q,placement,?_⟩
  let R := (Finset.range n).erase (i+1)
  have m1 : i+1∈Finset.range n := Finset.mem_range.mpr (by omega)
  have m2 : i∈R := Finset.mem_erase.mpr ⟨by omega,Finset.mem_range.mpr (by omega)⟩
  have sum_formula (f : ℕ→ℕ) :
      ∑ j ∈ Finset.range n, f j = (∑ j ∈ R.erase i, f j)+f i+f (i+1) :=
    (Finset.sum_erase_add _ _ m1).symm.trans
      (congrArg (fun L : ℕ => L+f (i+1)) (Finset.sum_erase_add _ _ m2).symm)
  have core : (∑ j ∈ R.erase i, D.d (q j) (q (j+1))) =
      ∑ j ∈ R.erase i, D.d (p j) (p (j+1)) := by
    apply Finset.sum_congr rfl
    intro j hj
    have ji := (Finset.mem_erase.mp hj).1
    have jj := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    simp only [q,ite_eq_right jj,ite_eq_right (show j+1≠i+1 by omega)]
  unfold chainLength
  rw [sum_formula (fun j => D.d (q j) (q (j+1))),sum_formula (fun j => D.d (p j) (p (j+1))),
    core,before,common,show i+1+1=i+2 by omega,after]
  omega

/-- Every consecutive pair in a chain of convex pieces can be
joined across their common part with no loss at the chosen corner. -/
theorem convex_chain_has_zero_corner_defect (medians : HasMedians D) (Y : ℕ→Set V)
    {n : ℕ} (positive : 0<n) {x y : V} (start : x∈Y 0) (finish : y∈Y (n-1))
    (convex : ∀ i<n, Convex D (Y i))
    (meet : ∀ i, i+1<n → (Y i∩Y (i+1)).Nonempty) :
    ∃ p, ChainPlacement Y n x y p ∧ BrokenGeodesic.Corners D p (fun _ => 0) n := by
  classical
  obtain ⟨q,ok⟩ := chain_placement_exists Y positive start finish meet
  let P (N : ℕ) := ∃ p, ChainPlacement Y n x y p ∧ chainLength D p n=N
  have existsLength : ∃ N, P N := ⟨chainLength D q n,q,ok,rfl⟩
  obtain ⟨p,hp,value⟩ := Nat.find_spec existsLength
  refine ⟨p,hp,?_⟩
  intro i hi
  obtain ⟨w,wa,wb⟩ := meet i (by omega)
  obtain ⟨r,inside,near⟩ := median_joins_convex_pieces medians (convex i (by omega))
    (convex (i+1) (by omega)) (hp.2.2 i (by omega)).1 (hp.2.2 (i+1) (by omega)).2 wa wb
  rw [show i+1+1=i+2 by omega] at near
  by_contra! tooLong
  have shorter : D.d (p i) r+D.d r (p (i+2)) < D.d (p i) (p (i+1))+D.d (p (i+1)) (p (i+2)) := by
    omega
  obtain ⟨p',hp',lt⟩ := shortened_replacement hp i hi inside shorter
  exact Nat.find_min existsLength (lt.trans_eq value) ⟨p',hp',rfl⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge.convex_chain_has_zero_corner_defect

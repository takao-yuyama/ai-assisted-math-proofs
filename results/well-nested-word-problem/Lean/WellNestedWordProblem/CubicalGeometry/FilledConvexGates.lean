import WellNestedWordProblem.CubicalGeometry.FilledConvexGrading

/-! A shortest path of minimal total depth has no interior peak:
a descending diamond would decrease the cost without changing
the length. From a nearest point of a convex set such a path
can only go up, which proves the gate identity. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.CubicalGeometry.SquarePaths WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge SimpleGraph
attribute [local instance] Electric.Combing.toGroup
set_option maxHeartbeats 2700000
noncomputable section

variable {G : Type} [GroupLaw G] {seeds : List (Set G)}
variable (disc : Discrete seeds) (K : Subgroup G) (loops : CubicalOrbitLoops seeds disc K)
local notation "V" => (FilledOrbitVertex disc K)
local notation "H" => (filledOrbitGraph disc K loops)
local notation "D" => (filledMetric disc K loops)

structure ShortestFilledReading (x y : V) where
  v : ℕ→V
  first : v 0=x
  last : v ((D).d x y)=y
  step : ∀ i<(D).d x y,(H).Adj (v i) (v (i+1))

theorem ShortestFilledReading.distance {x y : V} (p : ShortestFilledReading disc K loops x y)
    (i j : ℕ) (le : i≤j) (last : j≤(D).d x y) : (D).d (p.v i) (p.v j)=j-i := by
  let n := (D).d x y
  have upper (a b : ℕ) (hab : a≤b) (hbn : b≤n) : (D).d (p.v a) (p.v b)≤b-a := by
    induction b with
    | zero =>
      have eq : a=0 := Nat.le_zero.mp hab
      rw [eq,(D).refl]
    | succ b ih =>
      by_cases eq : a=b+1
      · rw [eq,(D).refl]
        exact Nat.zero_le _
      · have path := ih (by omega) (by omega)
        have d : (D).d (p.v b) (p.v (b+1))=1 := dist_eq_one_iff_adj.mpr (p.step b (by omega))
        have bound := (D).triangle (p.v a) (p.v b) (p.v (b+1))
        omega
  have d₁ := upper 0 i (Nat.zero_le _) (le.trans last)
  have d₂ := upper i j le last
  have d₃ := upper j n last le_rfl
  have begin := (D).triangle (p.v 0) (p.v i) (p.v j)
  have finish := (D).triangle (p.v 0) (p.v j) (p.v n)
  have startEnd : (D).d (p.v 0) (p.v n)=n := congrArg₂ (D).d p.first p.last
  rw [startEnd] at finish
  omega

private theorem shortest_reading_exists (x y : V) : Nonempty (ShortestFilledReading disc K loops x y) := by
  obtain ⟨p,h₁,h₂,len⟩ := filled_metric_geodesic disc K loops x y
  refine ⟨⟨p.v,h₁,?_,?_⟩⟩
  · rw [←len]
    exact h₂
  · intro j hj
    exact dist_eq_one_iff_adj.mp (by
      change (D).d (p.v j) (p.v (j+1))=1
      rw [p.iso j (j+1) (by omega) (by omega)]
      omega)

variable (geometry : FilledSquareGeometry disc K) (embed : CellsEmbedded seeds K)
local notation "Depth" => (filledDepth disc K geometry embed loops)

theorem filled_shortest_reading_without_peaks (o x y : V) :
    ∃ p : ShortestFilledReading disc K loops x y,
      ∀ i,i+2≤(D).d x y →
        ¬ (Depth o (p.v i)+1=Depth o (p.v (i+1)) ∧ Depth o (p.v (i+2))+1=Depth o (p.v (i+1))) := by
  classical
  let n := (D).d x y
  let cost (p : ShortestFilledReading disc K loops x y) := ∑ j∈Finset.range (n+1),Depth o (p.v j)
  let first := (shortest_reading_exists disc K loops x y).some
  obtain ⟨m,⟨p,atP⟩,minimal⟩ := Nat.findX (p:=fun m=>∃ p : ShortestFilledReading disc K loops x y,cost p=m)
    ⟨cost first,first,rfl⟩
  refine ⟨p,fun i hi peak=>?_⟩
  let B := filledGrading disc K geometry embed loops o
  have apart : p.v i≠p.v (i+2) := by
    intro eq
    have d := p.distance disc K loops i (i+2) (by omega) hi
    rw [eq,(D).refl] at d
    omega
  obtain ⟨q,before,after,below⟩ := B.diamond (p.step i (by omega)) (p.step (i+1) (by omega)).symm
    peak.1 peak.2 apart
  let u := Function.update p.v (i+1) q
  have read (j : ℕ) (diff : j≠i+1) : u j=p.v j := Function.update_of_ne diff _ _
  have mark : u (i+1)=q := Function.update_self _ _ _
  have walk (j : ℕ) (hj : j<n) : (H).Adj (u j) (u (j+1)) := by
    by_cases left : j=i+1
    · subst j
      rw [mark,read (i+2) (by omega)]
      exact after
    · by_cases right : j+1=i+1
      · have eq : j=i := by omega
        subst j
        rw [read i (by omega),mark]
        exact (show (H).Adj q (p.v i) from before).symm
      · rw [read j left,read (j+1) right]
        exact p.step j hj
  let q' : ShortestFilledReading disc K loops x y :=
    ⟨u,(read 0 (by omega)).trans p.first,(read n (by omega)).trans p.last,walk⟩
  let rest := (Finset.range (n+1)).erase (i+1)
  have member : i+1∈Finset.range (n+1) := Finset.mem_range.mpr (by omega)
  have same : ∑ j∈rest,Depth o (u j) = ∑ j∈rest,Depth o (p.v j) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [read j (Finset.mem_erase.mp hj).1]
  have oldCost : cost p=(∑ j∈rest,Depth o (p.v j))+Depth o (p.v (i+1)) :=
    (Finset.sum_erase_add _ _ member).symm
  have newCost : cost q'=(∑ j∈rest,Depth o (p.v j))+Depth o q := by
    change (∑ j∈Finset.range (n+1),Depth o (u j))=_
    rw [←Finset.sum_erase_add _ _ member]
    exact congrArg₂ (·+·) same (congrArg (Depth o) mark)
  have decrease : cost q' < m := by
    change Depth o q+1=Depth o (p.v i) at below
    rw [←atP,oldCost,newCost]
    omega
  exact minimal _ decrease ⟨q',rfl⟩

include geometry embed in
theorem filled_convex_gated (S : Set V) (nonempty : S.Nonempty) (convex : Convex D S) :
    Gated D S := by
  classical
  intro o
  obtain ⟨a,atA⟩ := nonempty
  obtain ⟨r,⟨x,inS,atX⟩,minimum⟩ := Nat.findX (p:=fun n=>∃ x∈S,(D).d o x=n)
    ⟨_,a,atA,rfl⟩
  refine ⟨x,inS,fun y inY=>?_⟩
  obtain ⟨p,noPeak⟩ := filled_shortest_reading_without_peaks disc K loops geometry embed o x y
  let n := (D).d x y
  have visits (i : ℕ) (hi : i≤n) : p.v i∈S := by
    refine convex x inS y inY (p.v i) ?_
    have left := p.distance disc K loops 0 i (Nat.zero_le _) hi
    have right := p.distance disc K loops i n hi le_rfl
    rw [p.first] at left
    rw [show p.v n=y from p.last] at right
    omega
  have lower (i : ℕ) (hi : i≤n) : Depth o x≤Depth o (p.v i) := by
    rw [filled_depth_eq_distance,filled_depth_eq_distance]
    change (D).d o x≤(D).d o (p.v i)
    rw [atX]
    by_contra! small
    exact minimum _ small ⟨p.v i,visits i hi,rfl⟩
  have rises (i : ℕ) (hi : i<n) : Depth o (p.v i)+1=Depth o (p.v (i+1)) := by
    induction i with
    | zero =>
      have layers := (filledGrading disc K geometry embed loops o).layers (p.step 0 hi)
      rcases layers with first|down
      · exact first
      · have bound := lower 1 (by omega)
        change Depth o (p.v 1)+1=Depth o (p.v 0) at down
        rw [p.first] at down
        omega
    | succ i ih =>
      rcases (filledGrading disc K geometry embed loops o).layers (p.step (i+1) hi) with up|down
      · exact up
      · exact (noPeak i (by omega) ⟨ih (by omega),down⟩).elim
  have height (i : ℕ) (hi : i≤n) : Depth o (p.v i)=Depth o x+i := by
    induction i with
    | zero => rw [p.first,Nat.add_zero]
    | succ i ih =>
      have rising := rises i (by omega)
      calc
        Depth o (p.v (i+1)) = Depth o (p.v i)+1 := rising.symm
        _ = Depth o x+(i+1) := by rw [ih (by omega),Nat.add_assoc]
  have last := height n le_rfl
  rw [show p.v n=y from p.last,filled_depth_eq_distance,filled_depth_eq_distance] at last
  exact last

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_shortest_reading_without_peaks
#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_convex_gated

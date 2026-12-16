import WellNestedWordProblem.CubicalGeometry.RelativeFilledBanks
import WellNestedWordProblem.CubicalGeometry.FilledConvexGates

/-! Along a shortest path in a convex subgraph, each crossed
wall separates the endpoints and occurs at most once.
The separating wall set is finite. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge SimpleGraph
attribute [local instance] Electric.Combing.toGroup
set_option maxHeartbeats 3000000
noncomputable section

variable {G : Type} [GroupLaw G] {seeds : List (Set G)}
variable (disc : Discrete seeds) (K : Subgroup G) (loops : CubicalOrbitLoops seeds disc K)

local notation "V" => (FilledOrbitVertex disc K)
local notation "E" => (FilledOrbitGerm disc K)
local notation "D" => (filledMetric disc K loops)
local notation "H" => (filledOrbitGraph disc K loops)
local notation "O" => (FilledOrientedWall disc K loops)
local notation "Src" => (filledGermSource disc K)
local notation "Dst" => (filledGermTarget disc K)
local notation "Side" => (filledDirectedSide disc K loops)
local notation "Rev" => (reverseFilledGerm disc K)
local notation "Orient" => (orientedWallOfFilledGerm disc K loops)

abbrev RelativeFilledWalls (S : Set V) :=
  {w : O // ∃ e : E,Orient e=w ∧ Src e∈S ∧ Dst e∈S}

def relativeFilledSeparators (S : Set V) (x y : V) : Set (RelativeFilledWalls disc K loops S) :=
  {w | ¬(x∈w.val.val ↔ y∈w.val.val)}

private theorem relative_filled_shortest_reading (x y : V) :
    Nonempty (ShortestFilledReading disc K loops x y) := by
  obtain ⟨p,start,finish,count⟩ := filled_metric_geodesic disc K loops x y
  refine ⟨p.v,start,?_,?_⟩
  · rw [←count]
    exact finish
  · intro i hi
    exact dist_eq_one_iff_adj.mp (by
      change (D).d (p.v i) (p.v (i+1))=1
      rw [p.iso i (i+1) (by omega) (by omega)]
      omega)

theorem ShortestFilledReading.between_indices {x y : V} (p : ShortestFilledReading disc K loops x y)
    (i j k : ℕ) (ij : i≤j) (jk : j≤k) (hk : k≤(D).d x y) :
    (D).d (p.v i) (p.v j)+(D).d (p.v j) (p.v k)=(D).d (p.v i) (p.v k) := by
  rw [p.distance disc K loops i j ij (jk.trans hk),p.distance disc K loops j k jk hk,
    p.distance disc K loops i k (ij.trans jk) hk]
  omega

variable (geometry : FilledSquareGeometry disc K) (embed : CellsEmbedded seeds K)

include geometry embed in
theorem relative_filled_separators_finite {S : Set V} (convex : Convex D S) {x y : V} (hx : x∈S) (hy : y∈S) :
    (relativeFilledSeparators disc K loops S x y).Finite := by
  classical
  obtain ⟨p⟩ := relative_filled_shortest_reading disc K loops x y
  let n := (D).d x y
  have atS (j : ℕ) (hj : j≤n) : p.v j∈S := by
    have between := p.between_indices disc K loops 0 j n (Nat.zero_le _) hj le_rfl
    rw [p.first,show p.v n=y from p.last] at between
    exact convex x hx y hy (p.v j) between
  have all (i : Fin n) : ∃ e : E, Src e=p.v i.val ∧ Dst e=p.v (i.val+1) :=
    filled_adjacency_has_germ disc K (p.step i.val i.isLt)
  choose e source target using all
  have edgeAt (f : E) (at0 : p.v 0∈Side f) (outLast : p.v n∉Side f) : ∃ i : Fin n,Side (e i)=Side f := by
    have changeAt (k : ℕ) (out : p.v k∉Side f) : ∃ i,i<k ∧ p.v i∈Side f ∧ p.v (i+1)∉Side f := by
      induction k with
      | zero => exact (out at0).elim
      | succ k ih =>
        by_cases was : p.v k∈Side f
        · exact ⟨k,Nat.lt_succ_self _,was,out⟩
        · obtain ⟨i,small,inside,outside⟩ := ih was
          exact ⟨i,small.trans (Nat.lt_succ_self _),inside,outside⟩
    obtain ⟨i,lt,inside,outside⟩ := changeAt n outLast
    let a : Fin n := ⟨i,lt⟩
    exact ⟨a,filled_crossing_germ_reads_same_side disc K loops geometry embed f (e a)
      ((source a).symm ▸ inside) ((target a).symm ▸ outside)⟩
  let list (p : Fin n × Bool) : O := if p.2 then Orient (e p.1) else Orient (Rev (e p.1))
  have cover : Set.MapsTo (fun w : RelativeFilledWalls disc K loops S=>w.val)
      (relativeFilledSeparators disc K loops S x y) (Set.range list) := by
    intro w h
    obtain ⟨f,read,_,_⟩ := w.property
    have changedSides : ¬(x∈Side f ↔ y∈Side f) := by
      change ¬(x∈w.val.val ↔ y∈w.val.val) at h
      rwa [←read] at h
    by_cases startsIn : x∈Side f
    · have endsIn : y∉Side f := fun hy=>changedSides ⟨fun _=>hy,fun _=>startsIn⟩
      obtain ⟨i,eq⟩ := edgeAt f (p.first.symm ▸ startsIn) (p.last.symm ▸ endsIn)
      exact ⟨(i,true),(Subtype.ext eq).trans read⟩
    · have endsIn : y∈Side f := by
        by_contra endsIn
        exact changedSides ⟨fun h=>(startsIn h).elim,fun h=>(endsIn h).elim⟩
      have inside : p.v 0∈Side (Rev f) := by rw [p.first,filled_reverse_directed_side]; exact startsIn
      have outside : p.v n∉Side (Rev f) := by
        rw [show p.v n=y from p.last,filled_reverse_directed_side]
        exact fun hyp=>hyp endsIn
      obtain ⟨i,eq⟩ := edgeAt (Rev f) inside outside
      have final : Side (Rev (e i))=Side f := by
        rw [filled_reverse_directed_side,eq,filled_reverse_directed_side,compl_compl]
      exact ⟨(i,false),(Subtype.ext final).trans read⟩
  exact (Set.finite_range list).of_injOn cover Subtype.val_injective.injOn

include geometry embed in
theorem relative_filled_distance_le_separators {S : Set V} (convex : Convex D S) {x y : V}
    (hx : x∈S) (hy : y∈S) :
    (D).d x y≤(relativeFilledSeparators disc K loops S x y).ncard := by
  classical
  obtain ⟨p⟩ := relative_filled_shortest_reading disc K loops x y
  let n := (D).d x y
  have atS (j : ℕ) (hj : j≤n) : p.v j∈S := by
    have between := p.between_indices disc K loops 0 j n (Nat.zero_le _) hj le_rfl
    rw [p.first,show p.v n=y from p.last] at between
    exact convex x hx y hy (p.v j) between
  have all (i : Fin n) : ∃ e : E, Src e=p.v i.val ∧ Dst e=p.v (i.val+1) :=
    filled_adjacency_has_germ disc K (p.step i.val i.isLt)
  choose e source target using all
  let wall (i : Fin n) : RelativeFilledWalls disc K loops S :=
    ⟨Orient (e i),⟨e i,rfl,(source i).symm ▸ atS i.val i.isLt.le,(target i).symm ▸ atS (i.val+1) (by omega)⟩⟩
  have inside (i : Fin n) : p.v i.val∈Side (e i) := source i ▸ filled_directed_side_has_source disc K loops (e i)
  have outside (i : Fin n) : p.v (i.val+1)∉Side (e i) := target i ▸ filled_directed_side_excludes_target disc K loops (e i)
  have separates (i : Fin n) : wall i∈relativeFilledSeparators disc K loops S x y := by
    have atFirst : x∈Side (e i) := by
      by_contra h
      have middle := p.between_indices disc K loops 0 i.val (i.val+1) (Nat.zero_le _) (by omega) (by omega)
      rw [p.first] at middle
      exact (filled_opposite_directed_side_convex disc K loops geometry embed (e i) h (outside i) middle) (inside i)
    have atLast : y∉Side (e i) := by
      intro h
      have middle := p.between_indices disc K loops i.val (i.val+1) n (by omega) (by omega) le_rfl
      rw [show p.v n=y from p.last] at middle
      exact outside i (filled_directed_side_convex disc K loops geometry embed (e i) (inside i) h middle)
    exact fun h=>atLast (h.mp atFirst)
  have increasing {i j : Fin n} (lt : i<j) (equal : wall i=wall j) : False := by
    have eq : Side (e i)=Side (e j) := congrArg (fun z=>z.val.val) equal
    have next : p.v j.val∈Side (e i) := eq.symm ▸ inside j
    have between := p.between_indices disc K loops i.val (i.val+1) j.val (by omega) (by omega) j.isLt.le
    exact outside i (filled_directed_side_convex disc K loops geometry embed (e i) (inside i) next between)
  have inj : Function.Injective wall := by
    intro i j equal
    rcases lt_trichotomy i j with lt|same|greater
    · exact (increasing lt equal).elim
    · exact same
    · exact (increasing greater equal.symm).elim
  let _ : Finite (relativeFilledSeparators disc K loops S x y) :=
    (relative_filled_separators_finite disc K loops geometry embed convex hx hy).to_subtype
  have size : Nat.card (Fin n)≤Nat.card (relativeFilledSeparators disc K loops S x y) :=
    Nat.card_le_card_of_injective (fun i=>⟨wall i,separates i⟩)
      (fun _ _ eq=>inj (congrArg Subtype.val eq))
  simpa only [Nat.card_fin,Nat.card_coe_set_eq] using size

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.relative_filled_distance_le_separators

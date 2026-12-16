import WellNestedWordProblem.MalnormalSpecialQuotients.ConvexChainGeometry
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! When different incident overlaps are far apart, the nerve of
convex carriers has no cycles and the union is quasiconvex. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore
open SimpleGraph
open scoped BigOperators
noncomputable section

variable {V I : Type} {D : Distance V}

def SeparatedCarrierTurns (D : Distance V) (C : ℕ) (X : SimpleGraph I) (Y : I→Set V) : Prop :=
  ∀ i j k, X.Adj i j → X.Adj j k → i≠k →
    ∀ a∈Y i∩Y j, ∀ b∈Y j∩Y k, 2*C<D.d a b

private theorem walk_carrier_geometry (geo : Geodesic D) (medians : HasMedians D) (C : ℕ)
    (hyp : Rips.FourPoint D C) {X : SimpleGraph I} (Y : I→Set V)
    (convex : ∀ j, Convex D (Y j))
    (overlap : ∀ {i j}, X.Adj i j → (Y i∩Y j).Nonempty)
    (apart : SeparatedCarrierTurns D C X Y)
    {i j : I} (w : X.Walk i j)
    (reduced : ∀ t, 0<t → t<w.length → w.getVert (t-1)≠w.getVert (t+1))
    {x y : V} (start : x∈Y i) (finish : y∈Y j) :
    (∃ p, ChainPlacement (Y ∘ w.getVert) (w.length+1) x y p ∧
      chainLength D p (w.length+1)≤2*D.d x y) ∧ ArcNear D (⋃ k, Y k) x y (10*C) := by
  let Z := Y ∘ w.getVert
  have begin : x∈Z 0 := by simpa [Z] using start
  have last : y∈Z (w.length+1-1) := by simpa [Z] using finish
  have far : ∀ t, 0 < t → t+1 < w.length+1 →
      ∀ a∈Z (t-1)∩Z t, ∀ b∈Z t∩Z (t+1), 2*C<D.d a b := by
    intro t ht tMax a ha b hb
    have first := w.adj_getVert_succ (i := t-1) (by omega)
    have last := w.adj_getVert_succ (i := t) (by omega)
    rw [show t-1+1=t by omega] at first
    exact apart _ _ _ first last (reduced t ht (by omega)) a ha b hb
  obtain ⟨cost,near⟩ := convex_chain_geometry geo medians C hyp Z (by omega) begin last
    (fun k _ => convex (w.getVert k)) (fun t ht => overlap (w.adj_getVert_succ (by omega))) far
  exact ⟨cost,fun a l r q hq => by
    obtain ⟨b,hb,close⟩ := near a l r q hq
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hb
    exact ⟨b,Set.mem_iUnion.mpr ⟨w.getVert k.val,hk⟩,close⟩⟩

theorem union_quasiconvex_of_connected_carrier_nerve (geo : Geodesic D) (medians : HasMedians D) (C : ℕ)
    (hyp : Rips.FourPoint D C) {X : SimpleGraph I} (Y : I→Set V) (connected : X.Preconnected)
    (convex : ∀ j, Convex D (Y j)) (overlap : ∀ {i j}, X.Adj i j → (Y i∩Y j).Nonempty)
    (apart : SeparatedCarrierTurns D C X Y) : SetConvex D (⋃ j, Y j) (10*C) := by
  classical
  intro p begin finish k hk
  obtain ⟨i,inside⟩ := Set.mem_iUnion.mp begin
  obtain ⟨j,there⟩ := Set.mem_iUnion.mp finish
  let w := (connected i j).some.toPath
  have reduced (t : ℕ) (ht : 0<t) (within : t<w.val.length) :
      w.val.getVert (t-1)≠w.val.getVert (t+1) := by
    intro same
    have index := w.property.getVert_injOn (show t-1≤w.val.length by omega)
      (show t+1≤w.val.length by omega) same
    omega
  exact (walk_carrier_geometry geo medians C hyp Y convex overlap apart w.val reduced inside there).2
    p rfl rfl k hk

/-- Close points of a carrier nerve lie in the same or adjacent
pieces when the intervening overlap gap is larger than twice
their distance. -/
theorem close_carriers_are_adjacent (geo : Geodesic D) (medians : HasMedians D) (C K : ℕ)
    (hCK : C≤K) (hyp : Rips.FourPoint D C) {X : SimpleGraph I} (Y : I→Set V)
    (connected : X.Preconnected) (convex : ∀ j, Convex D (Y j))
    (overlap : ∀ {i j}, X.Adj i j → (Y i∩Y j).Nonempty)
    (apart : SeparatedCarrierTurns D K X Y) {i j : I} {x y : V}
    (hx : x∈Y i) (hy : y∈Y j) (close : D.d x y≤K) : i=j ∨ X.Adj i j := by
  classical
  let w := (connected i j).some.toPath
  have reduced (t : ℕ) (ht : 0<t) (within : t<w.val.length) :
      w.val.getVert (t-1)≠w.val.getVert (t+1) := by
    intro same
    have index := w.property.getVert_injOn (show t-1≤w.val.length by omega)
      (show t+1≤w.val.length by omega) same
    omega
  have small : w.val.length<2 := by
    by_contra! large
    have shortTurns : SeparatedCarrierTurns D C X Y := by
      intro a b c ab bc ne u hu v hv
      exact (Nat.mul_le_mul_left 2 hCK).trans_lt (apart a b c ab bc ne u hu v hv)
    obtain ⟨⟨p,place,bound⟩,_⟩ :=
      walk_carrier_geometry geo medians C hyp Y convex overlap shortTurns w.val reduced hx hy
    have wide := apart (w.val.getVert 0) (w.val.getVert 1) (w.val.getVert 2)
      (w.val.adj_getVert_succ (i := 0) (by omega)) (w.val.adj_getVert_succ (i := 1) (by omega))
      (reduced 1 (by omega) (by omega)) (p 1)
      ⟨(place.2.2 0 (by omega)).2,(place.2.2 1 (by omega)).1⟩
      (p 2) ⟨(place.2.2 1 (by omega)).2,(place.2.2 2 (by omega)).1⟩
    have length := Finset.single_le_sum (f := fun t => D.d (p t) (p (t+1)))
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega : 1<w.val.length+1))
    change D.d (p 1) (p 2)≤chainLength D p (w.val.length+1) at length
    omega
  by_cases zero : w.val.length=0
  · exact Or.inl (w.val.getVert_zero.symm.trans (zero ▸ w.val.getVert_length))
  have one : w.val.length=1 := by omega
  have edge := w.val.adj_getVert_succ (i := 0) (by omega)
  rw [w.val.getVert_zero,show w.val.getVert 1=j from one ▸ w.val.getVert_length] at edge
  exact Or.inr edge

theorem acyclic_of_separated_carrier_turns (geo : Geodesic D) (medians : HasMedians D) (C : ℕ)
    (hyp : Rips.FourPoint D C) {X : SimpleGraph I} (Y : I→Set V)
    (convex : ∀ j, Convex D (Y j)) (overlap : ∀ {i j}, X.Adj i j → (Y i∩Y j).Nonempty)
    (apart : SeparatedCarrierTurns D C X Y) : X.IsAcyclic := by
  intro i w cycle
  have many := cycle.three_le_length
  have reduced (t : ℕ) (_ : 0<t) (with_ : t<w.length) :=
    cycle.getVert_sub_one_ne_getVert_add_one with_.le
  have edge := w.adj_getVert_succ (i := 0) (by omega)
  obtain ⟨x,hx,_⟩ := overlap edge
  rw [w.getVert_zero] at hx
  obtain ⟨⟨p,place,bound⟩,_⟩ := walk_carrier_geometry geo medians C hyp Y convex overlap apart w reduced hx hx
  have long := apart (w.getVert 0) (w.getVert 1) (w.getVert 2) edge
    (w.adj_getVert_succ (i := 1) (by omega)) (reduced 1 (by omega) (by omega))
    (p 1) ⟨(place.2.2 0 (by omega)).2,(place.2.2 1 (by omega)).1⟩
    (p 2) ⟨(place.2.2 1 (by omega)).2,(place.2.2 2 (by omega)).1⟩
  have length := Finset.single_le_sum (f := fun t => D.d (p t) (p (t+1)))
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega : 1<w.length+1))
  change D.d (p 1) (p 2)≤chainLength D p (w.length+1) at length
  rw [D.refl,Nat.mul_zero] at bound
  omega

end
end WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge.union_quasiconvex_of_connected_carrier_nerve
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge.acyclic_of_separated_carrier_turns
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge.close_carriers_are_adjacent

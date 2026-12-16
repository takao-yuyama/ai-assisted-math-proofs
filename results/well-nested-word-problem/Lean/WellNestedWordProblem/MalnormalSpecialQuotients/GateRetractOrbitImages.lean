import WellNestedWordProblem.MalnormalSpecialQuotients.GateNearIntersection
import WellNestedWordProblem.MalnormalSpecialQuotients.RelativeCoreGatePaths
import WellNestedWordProblem.MalnormalSpecialQuotients.OrbitEdgesInCarriers

/-! A gate onto a convex core descends to the induced graph in a
cover when short moves between its thickened sites preserve the
core. Synchronism makes the descended gate preserve intersections. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

theorem reachable_map_of_adj_or_eq {V W : Type} {X : SimpleGraph V} {Y : SimpleGraph W}
    (f : V→W) (maps : ∀ {x y}, X.Adj x y → Y.Adj (f x) (f y) ∨ f x=f y)
    {x y : V} (reach : X.Reachable x y) : Y.Reachable (f x) (f y) := by
  obtain ⟨p⟩ := reach
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons edge _ ih =>
    rcases maps edge with e|eq
    · exact e.reachable.trans ih
    · exact eq.symm ▸ ih

namespace ArtinWall

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.CarrierAmalgam WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development
open scoped Pointwise
noncomputable section
variable {G L V I : Type} [Group G] {E : L→L→Prop}
variable (X : Local E V) (o : V) [MulAction G (sites X o)]

private theorem gate_deck_equivariant
    (iso : ∀ (g : G) (x y : sites X o), (metric X o).d (g • x) (g • y)=(metric X o).d x y)
    (C : Set (sites X o)) (g : G) (stays : g • C=C)
    {x p : sites X o} (at_ : Gate (metric X o) C x p) :
    Gate (metric X o) C (g • x) (g • p) := by
  refine ⟨stays ▸ Set.smul_mem_smul_set at_.1,?_⟩
  intro y hy
  obtain ⟨v,hv,rfl⟩ := (show y∈g • C from stays.symm ▸ hy)
  rw [iso,iso,iso]
  exact at_.2 v hv

theorem core_intersection_connected_of_connected_thickening
    (iso : ∀ (g : G) (x y : sites X o), (metric X o).d (g • x) (g • y)=(metric X o).d x y)
    (C U : Set (sites X o)) (inside : C⊆U) (occupied : C.Nonempty)
    (cvC : Convex (metric X o) C)
    (safe : ∀ g : G, ∀ x∈U, ∀ y∈U, (metric X o).d x (g • y)≤1 → g • C=C)
    (B : I→Set (sites X o)) (cvB : ∀ i, Convex (metric X o) (B i))
    (hit : ∀ i (g : G), (U∩g • B i).Nonempty → (C∩g • B i).Nonempty) :
    let z := vertex (V := sites X o) G
    let Q := ⋂ i, z '' B i
    let Y := SimpleGraph.map z (developedGraph X o)
    (Y.induce (z '' U∩Q)).Preconnected → (Y.induce (z '' C∩Q)).Preconnected := by
  classical
  let z := vertex (V := sites X o) G
  let Q := ⋂ i, z '' B i
  let S := z '' U∩Q
  let T := z '' C∩Q
  let Y := SimpleGraph.map z (developedGraph X o)
  let D := metric X o
  change (Y.induce S).Preconnected → (Y.induce T).Preconnected
  intro connect
  have lifts (x : S) : ∃ y∈U, z y=x.val := x.property.1
  choose pre member preEq using lifts
  choose p gate using gated_of_medians (developed_has_medians X o) occupied cvC
  have selected (x : S) : z (p (pre x))∈T := by
    refine ⟨⟨_,(gate (pre x)).1,rfl⟩,Set.mem_iInter.mpr ?_⟩
    intro i
    obtain ⟨y,hy,readY⟩ := Set.mem_iInter.mp x.property.2 i
    obtain ⟨g,move⟩ := Quotient.exact ((preEq x).trans readY.symm)
    have there : pre x∈g • B i := ⟨y,hy,move⟩
    obtain ⟨a,inC,inB⟩ := hit i g ⟨pre x,member x,there⟩
    have gateB := gate_preserves_convex_side (convex_translate_of_isometric iso (cvB i) g)
      (gate (pre x)) inC there inB
    obtain ⟨v,hv,read⟩ := gateB
    exact ⟨v,hv,(vertex_smul g v).symm.trans (congrArg z read)⟩
  let f (x : S) : T := ⟨_,selected x⟩
  have transGate (g : G) (y : sites X o) (fixed : g • C=C) : p (g • y)=g • p y := by
    apply metric_sep X
    apply Nat.le_antisymm ?_ (Nat.zero_le _)
    exact (gate_nonexpansive (gate (g • y))
      (gate_deck_equivariant X o iso C g fixed (gate y))).trans (D.refl _).le
  have recovers (a : sites X o) (ha : a∈C) : p a=a := by
    refine metric_sep X _ _ ?_
    change D.d (p a) a=0
    have eq := ((gate a).2 a ha).symm
    change D.d a (p a)+D.d (p a) a=D.d a a at eq
    rw [D.refl] at eq
    omega
  have edgeOrEqual {x y : S} (edge : (Y.induce S).Adj x y) :
      (Y.induce T).Adj (f x) (f y) ∨ f x=f y := by
    have inGraph : Y.Adj (z (pre x)) (z (pre y)) := by
      rw [preEq x,preEq y]
      exact edge
    obtain ⟨v,_,readV,close⟩ := lift_induced_orbit_edge X o iso Set.univ
      (fun _ _ _ _ _ _ => Set.smul_set_univ ..) (Set.mem_univ _) (Set.mem_univ _) inGraph
    obtain ⟨g,move⟩ := Quotient.exact readV
    change g • pre y=v at move
    have near : D.d (pre x) (g • pre y)≤1 := by
      rw [move]
      exact Nat.le_of_eq close
    have fixed := safe g (pre x) (member x) (pre y) (member y) near
    have gates := gate_nonexpansive (gate (pre x)) (gate (g • pre y))
    have step : D.d (p (pre x)) (p (g • pre y))≤1 := gates.trans near
    have readGate : z (p (g • pre y))=(f y).val :=
      (congrArg z (transGate g (pre y) fixed)).trans (vertex_smul g _)
    by_cases equal : (f x).val=(f y).val
    · exact .inr (Subtype.ext equal)
    · apply Or.inl
      have distOne : D.d (p (pre x)) (p (g • pre y))=1 := by
        by_contra unequal
        have zero : D.d (p (pre x)) (p (g • pre y))=0 := by omega
        exact equal ((congrArg z (metric_sep X _ _ zero)).trans readGate)
      exact (SimpleGraph.map_adj' z (developedGraph X o) _ _).mpr
        ⟨equal,p (pre x),p (g • pre y),distOne,rfl,readGate⟩
  let included : T→S := fun x => ⟨x.val,Set.image_mono inside x.property.1,x.property.2⟩
  have fixed (x : T) : f (included x)=x := by
    obtain ⟨a,ha,read⟩ := x.property.1
    obtain ⟨g,translate⟩ := Quotient.exact ((preEq (included x)).trans read.symm)
    change g • a=pre (included x) at translate
    have near : D.d (pre (included x)) (g • a)≤1 := by rw [translate,D.refl]; omega
    have same := safe g (pre (included x)) (member (included x)) a (inside ha) near
    apply Subtype.ext
    change z (p (pre (included x)))=x.val
    rw [←translate,transGate g a same,recovers a ha]
    exact (vertex_smul g a).trans read
  intro x y
  have path := reachable_map_of_adj_or_eq f edgeOrEqual (connect (included x) (included y))
  rw [fixed x,fixed y] at path
  exact path

end
end ArtinWall
end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.core_intersection_connected_of_connected_thickening

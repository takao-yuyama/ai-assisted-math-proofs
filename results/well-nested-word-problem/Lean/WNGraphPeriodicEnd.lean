import WNGraphFiniteCuts

/-! In a graph with a free cyclic action, two ends distinguished by the two
tails of one orbit force the quotient of the vertex set to be finite. -/

namespace WellNestedWordProblem.GraphEnds

open Set SimpleGraph CategoryTheory

variable {X Y : Type} {D : SimpleGraph X}

private theorem finite_of_disjoint_infinite_components [D.LocallyFinite]
    (connected : D.Preconnected) (B : Finset X) {U : Set X}
    (avoid : ∀ C : D.ComponentCompl B, C.supp.Infinite → Disjoint C.supp U) : U.Finite := by
  classical
  let _ : Fact D.Preconnected := ⟨connected⟩
  let I := {C : D.ComponentCompl B // C.supp.Finite}
  apply (B.finite_toSet.union (Set.finite_iUnion (fun C : I => C.property))).subset
  intro x hx
  by_cases out : x ∈ B
  · exact Or.inl out
  let C := D.componentComplMk out
  have member : x ∈ C := D.componentComplMk_mem out
  have finite : C.supp.Finite := by
    by_contra infinite
    exact Set.disjoint_left.mp (avoid C infinite) member hx
  exact Or.inr (Set.mem_iUnion.mpr ⟨⟨C, finite⟩, member⟩)

/-- In a connected, locally finite, infinite one-ended graph, each finite
obstacle leaves a component containing all but finitely many vertices. -/
theorem exists_cofinite_component_compl [D.LocallyFinite] [Infinite X]
    (connected : D.Preconnected) (oneEnd : Subsingleton D.end) (B : Finset X) :
    ∃ C : D.ComponentCompl B, C.suppᶜ.Finite := by
  let _ : Fact D.Preconnected := ⟨connected⟩
  obtain ⟨x, hx⟩ := D.nonempty_ends_of_infinite
  let a : D.end := ⟨x, hx⟩
  refine ⟨a.val (Opposite.op B), finite_of_disjoint_infinite_components connected B (fun C infinite => ?_)⟩
  obtain ⟨b, atB⟩ := exists_end_at_component connected C infinite
  have same : C = a.val (Opposite.op B) := atB.symm.trans (congrArg
    (fun e : D.end => e.val (Opposite.op B)) (oneEnd.elim b a))
  rw [same]
  exact disjoint_compl_right

/-- Two vertices in a component beyond the obstacle are joined by a walk
whose vertices all avoid the obstacle. -/
theorem exists_walk_avoiding_of_mem_component {B : Finset X} {C : D.ComponentCompl B}
    {x y : X} (hx : x ∈ C) (hy : y ∈ C) :
    ∃ w : D.Walk x y, ∀ z ∈ w.support, z ∉ B := by
  obtain ⟨hxB, hxC⟩ := hx
  obtain ⟨hyB, hyC⟩ := hy
  obtain ⟨w⟩ := ConnectedComponent.eq.mp (hxC.trans hyC.symm)
  let inclusion : D.induce ((B : Set X)ᶜ) →g D := ⟨Subtype.val, fun h => h⟩
  refine ⟨w.map inclusion, fun z hz => ?_⟩
  rw [Walk.support_map] at hz
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp hz
  exact u.property

private theorem eventually_translate_walk_avoids
    (T : ℤ → D ≃g D) (free : ∀ x, Function.Injective (fun n => T n x))
    {u v : X} (w : D.Walk u v) (B : Finset X) :
    ∃ R : ℤ, ∀ n, (R ≤ n ∨ n ≤ -R) → ∀ x ∈ w.support, T n x ∉ B := by
  classical
  let forbidden := ⋃ x ∈ (w.support.toFinset : Set X), (fun n => T n x) ⁻¹' (B : Set X)
  have finite : forbidden.Finite := w.support.toFinset.finite_toSet.biUnion
    (fun x _ => B.finite_toSet.preimage (free x).injOn)
  obtain ⟨upper, atMost⟩ := finite.bddAbove
  obtain ⟨lower, atLeast⟩ := finite.bddBelow
  refine ⟨max (upper + 1) (1 - lower), fun n far x hx hB => ?_⟩
  have hit : n ∈ forbidden := Set.mem_iUnion₂.mpr ⟨x, List.mem_toFinset.mpr hx, hB⟩
  have leUpper : n ≤ upper := atMost hit
  have geLower : lower ≤ n := atLeast hit
  have above := le_max_left (upper + 1) (1 - lower)
  have below := le_max_right (upper + 1) (1 - lower)
  rcases far with plus | minus <;> omega

private theorem translate_mem_component_of_walk
    (T : D ≃g D) {u v : X} (w : D.Walk u v) {B : Finset X}
    (C : D.ComponentCompl B) (start : T u ∈ C)
    (avoids : ∀ x ∈ w.support, T x ∉ B) : T v ∈ C := by
  induction w with
  | nil => exact start
  | cons edge w ih =>
    have away (x) (hx : x ∈ w.support) : T x ∉ B := avoids x (List.mem_cons_of_mem _ hx)
    exact ih (ComponentCompl.mem_of_adj _ _ start (away _ w.start_mem_support) (T.toHom.map_adj edge)) away

/-- Let finite obstacles leave at most two infinite components, each
containing a tail of one cyclic orbit. Then an invariant projection with
infinite image implies the graph has at most one end. -/
theorem subsingleton_end_of_periodic_tails [D.LocallyFinite]
    (connected : D.Preconnected) (T : ℤ → D ≃g D)
    (free : ∀ x, Function.Injective (fun n => T n x))
    (step : ∀ (n : ℤ) x, T (n+1) x = T 1 (T n x)) (base : X)
    (tails : ∀ B : Finset X, ∃ R : ℤ, ∃ P N : D.ComponentCompl B,
      (∀ n ≥ R, T n base ∈ P) ∧ (∀ n ≤ -R, T n base ∈ N) ∧
      ∀ C : D.ComponentCompl B, C.supp.Infinite → C = P ∨ C = N)
    (π : X → Y) (invariant : ∀ (n : ℤ) x, π (T n x) = π x)
    (infinite : (range π).Infinite) : Subsingleton D.end := by
  classical
  constructor
  intro e f
  by_contra distinct
  obtain ⟨B, split⟩ := exists_obstacle_of_end_ne distinct
  obtain ⟨R, P, N, plus, minus, only⟩ := tails B
  have different : P ≠ N := by
    intro eq
    subst N
    have atE := (only _ (D.end_componentCompl_infinite e _)).elim id id
    have atF := (only _ (D.end_componentCompl_infinite f _)).elim id id
    exact split (atE.trans atF.symm)
  clear only split distinct e f
  let Bad := {x | ¬ (x ∈ P ↔ T 1 x ∈ P)}
  have finiteBad : Bad.Finite := by
    let smallInv : ((T 1) ⁻¹' (B : Set X)).Finite := B.finite_toSet.preimage (T 1).injective.injOn
    let Inv := smallInv.toFinset
    let L := B ∪ Inv
    have left (x : X) (hx : x ∉ L) : x ∉ B := fun h => hx (Finset.mem_union_left _ h)
    have right (x : X) (hx : x ∉ L) : T 1 x ∉ B := fun h =>
      hx (Finset.mem_union_right _ (smallInv.mem_toFinset.mpr h))
    let c := ComponentCompl.lift (G := D) (K := (L : Set X)) (fun {x} _ => x ∈ P)
      (fun {x y} hx hy adj => propext ⟨fun p => ComponentCompl.mem_of_adj x y p (left y hy) adj,
        fun p => ComponentCompl.mem_of_adj y x p (left x hx) adj.symm⟩)
    let d := ComponentCompl.lift (G := D) (K := (L : Set X)) (fun {x} _ => T 1 x ∈ P)
      (fun {x y} hx hy adj => propext
        ⟨fun p => ComponentCompl.mem_of_adj _ _ p (right y hy) ((T 1).toHom.map_adj adj),
          fun p => ComponentCompl.mem_of_adj _ _ p (right x hx) ((T 1).toHom.map_adj adj.symm)⟩)
    obtain ⟨R', P', N', plus', minus', only'⟩ := tails L
    let M := max R R'
    have agreeP : c P' = d P' := by
      have h : T M base ∈ P' := plus' M (le_max_right _ _)
      obtain ⟨out, hit⟩ := h
      rw [← hit]
      change (T M base ∈ P) = (T 1 (T M base) ∈ P)
      rw [← step]
      exact propext (iff_of_true (plus M (le_max_left _ _)) (plus (M+1) (by dsimp [M]; omega)))
    have agreeN : c N' = d N' := by
      let j := -M - 1
      have h : T j base ∈ N' := minus' j (by dsimp [j, M]; omega)
      obtain ⟨out, hit⟩ := h
      rw [← hit]
      change (T j base ∈ P) = (T 1 (T j base) ∈ P)
      rw [← step]
      have outside (n : ℤ) (low : n ≤ -R) : T n base ∉ P := fun hp =>
        Set.disjoint_left.mp (ComponentCompl.pairwise_disjoint different) hp (minus n low)
      exact propext (iff_of_false (outside j (by dsimp [j, M]; omega))
        (outside (j+1) (by dsimp [j, M]; omega)))
    apply finite_of_disjoint_infinite_components connected L
    intro C hC
    have agree : c C = d C := by
      rcases only' C hC with rfl | rfl
      · exact agreeP
      · exact agreeN
    refine Set.disjoint_left.mpr (fun x hx hBad => ?_)
    obtain ⟨out, hit⟩ := hx
    rw [← hit] at agree
    exact hBad (iff_of_eq agree)
  apply infinite ((finiteBad.image π).subset ?_)
  rintro _ ⟨x, rfl⟩
  by_contra misses
  have same (n : ℤ) : T n x ∈ P ↔ T (n+1) x ∈ P := by
    by_contra changes
    apply misses
    exact ⟨T n x, by simpa only [Bad, Set.mem_ofPred_eq, step] using changes, invariant n x⟩
  have constant (n : ℤ) : T n x ∈ P ↔ T 0 x ∈ P := by
    induction n using Int.induction_on with
    | zero => rfl
    | succ i ih => exact (same i).symm.trans ih
    | pred i ih =>
      have prev := same (-(i : ℤ)-1)
      rw [sub_add_cancel] at prev
      exact prev.trans ih
  obtain ⟨w⟩ := connected base x
  obtain ⟨R', avoids⟩ := eventually_translate_walk_avoids T free w B
  let M := max R R'
  have hxP : T M x ∈ P := translate_mem_component_of_walk (T M) w P
    (plus M (le_max_left _ _)) (avoids M (Or.inl (le_max_right _ _)))
  have hxN : T (-M) x ∈ N := translate_mem_component_of_walk (T (-M)) w N
    (minus (-M) (neg_le_neg (le_max_left _ _))) (avoids (-M) (Or.inr (neg_le_neg (le_max_right _ _))))
  exact Set.disjoint_left.mp (ComponentCompl.pairwise_disjoint different)
    ((constant (-M)).mpr ((constant M).mp hxP)) hxN

end WellNestedWordProblem.GraphEnds

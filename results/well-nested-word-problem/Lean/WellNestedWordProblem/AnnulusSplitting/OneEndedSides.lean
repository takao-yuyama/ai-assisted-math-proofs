import WellNestedWordProblem.AnnulusSplitting.SideTails
import WNGraphPeriodicEnd
import WNGraphMidpointComponentCut

/-! Both induced vertex sides of a connected periodic track in the one-ended
regular cover are one-ended. The two track tails would otherwise give a
finite set meeting every orbit of one side, contrary to its infinite image
in the cyclic cover. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set SimpleGraph WellNestedWordProblem.GraphEnds WNExternal.OpenAI.Polyhedron

attribute [local instance] WNPlane.projectInstance

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} (v : Voltage K G) (a : G)
variable {S : Set (V × Geometry.Schreier.Vertex a)}

local notation "Shore" => SimpleGraph.induce (regularCutSide v a S) (liftedGraph v (1 : G))

omit [Fintype V] in
private def translateSideVertex (n : ℤ) (x : regularCutSide v a S) : regularCutSide v a S :=
  ⟨translateVertex (a ^ n) x.val, by
    change identityGraphToCoset v a (translateVertex (a ^ n) x.val) ∈ S
    rw [project_translate]
    exact x.property⟩

omit [Fintype V] in
private theorem translateSideVertex_add (i j : ℤ) (x : regularCutSide v a S) :
    translateSideVertex v a (i+j) x = translateSideVertex v a i (translateSideVertex v a j x) := by
  apply Subtype.ext
  change translateVertex (a ^ (i+j)) x.val = translateVertex (a ^ i) (translateVertex (a ^ j) x.val)
  rw [zpow_add, translateVertex_mul]

omit [Fintype V] in
private theorem translateSideVertex_zero (x : regularCutSide v a S) : translateSideVertex v a 0 x = x := by
  apply Subtype.ext
  change translateVertex (a ^ (0 : ℤ)) x.val = x.val
  rw [zpow_zero, translateVertex_one]

omit [Fintype V] in
private def translateRegularCutSide (n : ℤ) : (Shore) ≃g (Shore) where
  toFun := translateSideVertex v a n
  invFun := translateSideVertex v a (-n)
  left_inv x := by rw [← translateSideVertex_add, neg_add_cancel, translateSideVertex_zero]
  right_inv x := by rw [← translateSideVertex_add, add_neg_cancel, translateSideVertex_zero]
  map_rel_iff' {x y} := by
    constructor
    · intro edge
      have moved : (Shore).Adj (translateSideVertex v a (-n) (translateSideVertex v a n x))
          (translateSideVertex v a (-n) (translateSideVertex v a n y)) :=
        translateVertex_adj (a ^ (-n)) edge
      simpa only [← translateSideVertex_add, neg_add_cancel, translateSideVertex_zero] using moved
    · exact translateVertex_adj (a ^ n)

omit [Fintype V] [DecidableEq V] in
private theorem translateVertex_exponent_injective (live : Function.Injective (fun z : ℤ => a ^ z))
    (x : V × Geometry.Schreier.Vertex (1 : G)) : Function.Injective (fun n : ℤ => translateVertex (a ^ n) x) := by
  intro n j same
  have h := congrArg Prod.snd same
  change translateIdentity (a ^ n) x.2 = translateIdentity (a ^ j) x.2 at h
  generalize x.2 = s at h
  induction s using Quotient.inductionOn with
  | _ g =>
    change Geometry.Schreier.vertex 1 (a ^ n * g) = Geometry.Schreier.vertex 1 (a ^ j * g) at h
    have equal : a ^ n * g = a ^ j * g := identityCoset_injective h
    have samePower : a ^ n = a ^ j := mul_right_cancel equal
    exact live samePower

omit [Fintype V] in
private theorem translateRegularCutSide_free (live : Function.Injective (fun z : ℤ => a ^ z))
    (x : regularCutSide v a S) : Function.Injective (fun n => translateRegularCutSide v a n x) := by
  intro n j same
  apply translateVertex_exponent_injective a live x.val
  exact congrArg (fun x : regularCutSide v a S => x.val) same

@[instance_reducible]
private noncomputable def regularCutSideLocallyFinite : (Shore).LocallyFinite :=
  let _ := graphLocallyFinite v (1 : G)
  fun x => Fintype.ofInjective (fun y : (Shore).neighborSet x =>
    (⟨y.val.val, y.property⟩ : (liftedGraph v (1 : G)).neighborSet x.val))
    (fun _ _ h => Subtype.ext (Subtype.ext
      (congrArg (fun y : (liftedGraph v (1 : G)).neighborSet x.val => y.val) h)))

/-- The induced vertex graph of the chosen side of a connected periodic
track in the one-ended regular cover has exactly one end. -/
theorem regular_cut_side_one_end
    (connected : (liftedGraph v (1 : G)).Preconnected)
    (ambientEnd : Subsingleton (liftedGraph v (1 : G)).end)
    (live : Function.Injective (fun n : ℤ => a ^ n))
    (cut : FiniteCut (liftedGraph v a) S) (joined : (regularMidpointGraph v a S).Preconnected)
    (e : RegularCutEdge v a S) : Subsingleton (Shore).end ∧ Nonempty (Shore).end := by
  let _ := regularCutSideLocallyFinite v a (S := S)
  let I := (regularMidpointGraph v a S).connectedComponentMk e
  have preconnected : (Shore).Preconnected :=
    (preconnected_sides_of_component_crossingEdges connected I (crossingEdges_eq_of_preconnected joined I)).1
  let q := projectRegularCutEdge v a e
  let coord := regularCutEdgeIntegerEquiv v a (S := S) live
  let base := regularCutStart v a (coord (0, q))
  let T := translateRegularCutSide v a (S := S)
  let π (x : regularCutSide v a S) := identityGraphToCoset v a x.val
  have invariant (n : ℤ) (x : regularCutSide v a S) : π (T n x) = π x := project_translate n x.val
  have image : range π = S := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact x.property
    · intro hy
      obtain ⟨x, rfl⟩ := identityGraphToCoset_surjective v a y
      exact ⟨⟨x, hy⟩, rfl⟩
  have imageInf : (range π).Infinite := by rw [image]; exact cut.leftInfinite
  have relates (n : ℤ) : regularCutStart v a (coord (n, q)) = T n base := by
    have shift := regularCutEdgeIntegerEquiv_shift v a live n (0, q)
    simp only [add_zero] at shift
    change regularCutStart v a (regularCutEdgeIntegerEquiv v a live (n,q)) = T n base
    rw [shift]
    rfl
  have move (n : ℤ) (x : regularCutSide v a S) : T (n+1) x = T 1 (T n x) := by
    change translateSideVertex v a (n+1) x = _
    rw [add_comm n 1, translateSideVertex_add]
    rfl
  have hasTails (B : Finset (regularCutSide v a S)) : ∃ R : ℤ, ∃ P N : (Shore).ComponentCompl B,
      (∀ n ≥ R, T n base ∈ P) ∧ (∀ n ≤ -R, T n base ∈ N) ∧
      ∀ C : (Shore).ComponentCompl B, C.supp.Infinite → C = P ∨ C = N := by
    obtain ⟨R, _, P, N, plus, minus, only⟩ := infinite_regular_side_components_contain_tail
      v a connected ambientEnd live cut joined e B
    exact ⟨R, P, N, fun n high => relates n ▸ plus (n,q) high,
      fun n low => relates n ▸ minus (n,q) low, only⟩
  let _ : Fact (Shore).Preconnected := ⟨preconnected⟩
  let _ : Infinite (regularCutSide v a S) := Infinite.of_injective _ (translateRegularCutSide_free v a live base)
  exact ⟨subsingleton_end_of_periodic_tails preconnected T (translateRegularCutSide_free v a live)
    move base hasTails π invariant imageInf, Set.nonempty_coe_sort.mpr (Shore).nonempty_ends_of_infinite⟩

omit [Fintype V] in
private def regularMidpointGraphComplementIso : regularMidpointGraph v a Sᶜ ≃g regularMidpointGraph v a S where
  toEquiv := complementCrossingEquiv (liftedGraph v (1 : G)) (regularCutSide v a S)
  map_rel_iff' := ⟨fun h => h.elim Or.inr Or.inl, fun h => h.elim Or.inr Or.inl⟩

/-- Both induced vertex graphs on the sides of a connected periodic
track in the one-ended regular cover have exactly one end. -/
theorem regular_cut_both_sides_one_end
    (connected : (liftedGraph v (1 : G)).Preconnected)
    (ambientEnd : Subsingleton (liftedGraph v (1 : G)).end)
    (live : Function.Injective (fun n : ℤ => a ^ n))
    (cut : FiniteCut (liftedGraph v a) S) (joined : (regularMidpointGraph v a S).Preconnected)
    (e : RegularCutEdge v a S) :
    (Subsingleton (Shore).end ∧ Nonempty (Shore).end) ∧
    (Subsingleton ((liftedGraph v (1 : G)).induce (regularCutSide v a S)ᶜ).end ∧
      Nonempty ((liftedGraph v (1 : G)).induce (regularCutSide v a S)ᶜ).end) := by
  let F := regularMidpointGraphComplementIso v a (S := S)
  exact ⟨regular_cut_side_one_end v a connected ambientEnd live cut joined e,
    regular_cut_side_one_end v a connected ambientEnd live cut.complement
      (joined.map F.symm.toHom F.symm.surjective) (F.symm e)⟩

private theorem exists_walks_avoiding_on_regular_cut_side
    (connected : (Shore).Preconnected) (oneEnd : Subsingleton (Shore).end)
    [Infinite (regularCutSide v a S)] (B : Finset (V × Geometry.Schreier.Vertex (1 : G))) :
    ∃ F : Set (V × Geometry.Schreier.Vertex (1 : G)), F.Finite ∧
    ∀ x y : regularCutSide v a S, x.val ∉ F → y.val ∉ F →
      ∃ w : (liftedGraph v 1).Walk x.val y.val, ∀ z ∈ w.support, z ∈ regularCutSide v a S ∧ z ∉ B := by
  classical
  let _ := regularCutSideLocallyFinite v a (S := S)
  let h : (Subtype.val ⁻¹' (B : Set (V × Geometry.Schreier.Vertex (1 : G))) : Set (regularCutSide v a S)).Finite :=
    B.finite_toSet.preimage Subtype.val_injective.injOn
  obtain ⟨C, finite⟩ := exists_cofinite_component_compl connected oneEnd h.toFinset
  refine ⟨Subtype.val '' C.suppᶜ, finite.image _, fun x y hx hy => ?_⟩
  have memC (x : regularCutSide v a S) (hx : x.val ∉ Subtype.val '' C.suppᶜ) : x ∈ C := by
    by_contra outside
    exact hx ⟨x, outside, rfl⟩
  obtain ⟨w, avoid⟩ := exists_walk_avoiding_of_mem_component (memC x hx) (memC y hy)
  let incl : (Shore) →g liftedGraph v (1 : G) := ⟨Subtype.val, fun h => h⟩
  refine ⟨w.map incl, fun z hz => ?_⟩
  rw [Walk.support_map] at hz
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz
  exact ⟨u.property, fun hB => avoid u hu (h.mem_toFinset.mpr hB)⟩

/-- Outside a finite enlargement of an obstacle, any two vertices on
the same side can be joined along that side and avoid the obstacle. -/
theorem exists_regular_cut_same_side_walks_avoiding
    (connected : (liftedGraph v (1 : G)).Preconnected)
    (ambientEnd : Subsingleton (liftedGraph v (1 : G)).end)
    (live : Function.Injective (fun n : ℤ => a ^ n))
    (cut : FiniteCut (liftedGraph v a) S) (joined : (regularMidpointGraph v a S).Preconnected)
    (e : RegularCutEdge v a S) (B : Finset (V × Geometry.Schreier.Vertex (1 : G))) :
    ∃ F : Set (V × Geometry.Schreier.Vertex (1 : G)), F.Finite ∧
    ∀ (inside : Bool) (x y : V × Geometry.Schreier.Vertex (1 : G)),
      let U := if inside then regularCutSide v a S else (regularCutSide v a S)ᶜ
      x ∈ U → y ∈ U → x ∉ F → y ∉ F →
        ∃ w : (liftedGraph v 1).Walk x y, ∀ z ∈ w.support, z ∈ U ∧ z ∉ B := by
  let I := (regularMidpointGraph v a S).connectedComponentMk e
  obtain ⟨inside, outside⟩ := preconnected_sides_of_component_crossingEdges connected I
    (crossingEdges_eq_of_preconnected joined I)
  obtain ⟨left, right⟩ := regular_cut_both_sides_one_end v a connected ambientEnd live cut joined e
  let T := regularMidpointGraphComplementIso v a (S := S)
  let baseL := regularCutStart v a e
  let baseR := regularCutStart v a (T.symm e)
  let _ : Infinite (regularCutSide v a S) := Infinite.of_injective _ (translateRegularCutSide_free v a live baseL)
  let _ : Infinite (regularCutSide v a Sᶜ) := Infinite.of_injective _ (translateRegularCutSide_free v a live baseR)
  obtain ⟨F, finiteF, walksF⟩ := exists_walks_avoiding_on_regular_cut_side v a inside left.1 B
  obtain ⟨J, finiteJ, walksJ⟩ := exists_walks_avoiding_on_regular_cut_side (S := Sᶜ) v a outside right.1 B
  refine ⟨F ∪ J, finiteF.union finiteJ, fun sign x y hx hy hxF hyF => ?_⟩
  cases sign
  · exact walksJ ⟨x, hx⟩ ⟨y, hy⟩ (fun hx => hxF (Or.inr hx)) (fun hy => hyF (Or.inr hy))
  · exact walksF ⟨x, hx⟩ ⟨y, hy⟩ (fun hx => hxF (Or.inl hx)) (fun hy => hyF (Or.inl hy))

/-- Outside a sufficiently large finite set, vertices on opposite sides of
a connected periodic cut can be joined past the given finite obstacle by
crossing at any sufficiently far translate of a chosen edge, in either
direction along the orbit. The two walks on the sides have no crossings. -/
theorem exists_regular_cut_paths_through_either_tail
    (connected : (liftedGraph v (1 : G)).Preconnected)
    (ambientEnd : Subsingleton (liftedGraph v (1 : G)).end)
    (live : Function.Injective (fun n : ℤ => a ^ n))
    (cut : FiniteCut (liftedGraph v a) S) (joined : (regularMidpointGraph v a S).Preconnected)
    (e : RegularCutEdge v a S) (B : Finset (V × Geometry.Schreier.Vertex (1 : G))) :
    ∃ F : Set (V × Geometry.Schreier.Vertex (1 : G)), F.Finite ∧ ∃ R : ℤ,
    ∀ n, R ≤ n ∨ n ≤ -R → ∀ {x y : V × Geometry.Schreier.Vertex (1 : G)},
      x ∈ regularCutSide v a S → y ∉ regularCutSide v a S → x ∉ F → y ∉ F →
      let f := translateRegularMidpointGraph v a S n e
      ∃ (u : (liftedGraph v 1).Walk x f.val.1) (w : (liftedGraph v 1).Walk f.val.2 y),
        (∀ z ∈ u.support, z ∈ regularCutSide v a S ∧ z ∉ B) ∧
        (∀ z ∈ w.support, z ∉ regularCutSide v a S ∧ z ∉ B) := by
  obtain ⟨F, finite, walks⟩ := exists_regular_cut_same_side_walks_avoiding
    v a connected ambientEnd live cut joined e B
  let badL := (fun n : ℤ => translateVertex (a ^ n) e.val.1) ⁻¹' F
  let badR := (fun n : ℤ => translateVertex (a ^ n) e.val.2) ⁻¹' F
  have finiteLeft : badL.Finite := finite.preimage (translateVertex_exponent_injective a live e.val.1).injOn
  have finiteRight : badR.Finite := finite.preimage (translateVertex_exponent_injective a live e.val.2).injOn
  have small : (badL ∪ badR).Finite := finiteLeft.union finiteRight
  obtain ⟨upper, atMost⟩ := small.bddAbove
  obtain ⟨lower, atLeast⟩ := small.bddBelow
  let R := max (upper + 1) (1 - lower)
  refine ⟨F, finite, R, fun n far x y hx hy hxF hyF => ?_⟩
  have good : n ∉ badL ∪ badR := by
    intro bad
    have high : n ≤ upper := atMost bad
    have low : lower ≤ n := atLeast bad
    dsimp only [R] at far
    rcases far with plus | minus <;> omega
  let f := translateRegularMidpointGraph v a S n e
  obtain ⟨u, hu⟩ := walks true x f.val.1 hx f.property.2.1 hxF (fun hd => good (Or.inl hd))
  obtain ⟨w, hw⟩ := walks false f.val.2 y f.property.2.2 hy (fun hd => good (Or.inr hd)) hyF
  exact ⟨u, w, hu, hw⟩

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.regular_cut_both_sides_one_end
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.exists_regular_cut_paths_through_either_tail

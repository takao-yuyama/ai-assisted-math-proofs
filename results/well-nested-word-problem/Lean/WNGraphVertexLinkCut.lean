import WNGraphCutRays

/-! A link separates two ends if its incident-edge crossing has zero
periods but cannot be realized by a finitely supported vertex potential. -/

namespace WellNestedWordProblem.GraphEnds

open Set SimpleGraph

variable {V : Type} {D : SimpleGraph V}

/-- Any edge leaving a component of the graph punctured at `x` meets `x`. -/
theorem punctured_frontier_subset {x : V} (C : D.ComponentCompl ({x} : Set V)) :
    frontier D C.supp ⊆ insert x (D.neighborSet x) := by
  rintro u ⟨w, edge, different⟩
  by_cases hu : u = x
  · exact Or.inl hu
  by_cases hw : w = x
  · exact Or.inr (hw ▸ edge.symm)
  exact (different ⟨fun h => ComponentCompl.mem_of_adj u w h (by simpa using hw) edge,
    fun h => ComponentCompl.mem_of_adj w u h (by simpa using hu) edge.symm⟩).elim

/-- In a locally finite connected graph with at most one end, a component
outside one vertex is finite or has finite complement. -/
theorem punctured_finite_or_cofinite [D.LocallyFinite] (connected : D.Preconnected)
    (oneEnd : Subsingleton D.end) {x : V} (C : D.ComponentCompl ({x} : Set V)) :
    C.supp.Finite ∨ C.suppᶜ.Finite := by
  by_contra! infinite
  have finite := ((Set.toFinite (D.neighborSet x)).insert x).subset (punctured_frontier_subset C)
  obtain ⟨a,b,different⟩ :=
    (nontrivial_end_of_finite_cut connected ⟨infinite.1,infinite.2,finite⟩).exists_pair_ne
  exact different (oneEnd.elim a b)

/-- The directed crossing of a small link around `x` in the directions `T`. -/
noncomputable def linkCrossing (x : V) (T : Set V) (u w : V) : ℤ :=
  open Classical in (if u = x then cutValue T w else 0) - (if w = x then cutValue T u else 0)

theorem linkCrossing_diag (x : V) (T : Set V) (u : V) : linkCrossing x T u u = 0 := by
  simp [linkCrossing]

theorem linkCrossing_symm (x : V) (T : Set V) (u w : V) :
    linkCrossing x T w u = -linkCrossing x T u w := by
  simp [linkCrossing]

theorem linkCrossing_off_vertex {x u w : V} (T : Set V) (hu : u ≠ x) (hw : w ≠ x) :
    linkCrossing x T u w = 0 := by
  simp [linkCrossing,hu,hw]

/-- The integer sum of an edge function along a directed walk. -/
def walkIntegral (f : V → V → ℤ) {u w : V} (p : D.Walk u w) : ℤ :=
  (p.darts.map (fun d => f d.fst d.snd)).sum

@[simp] theorem walkIntegral_nil (f : V → V → ℤ) (u : V) :
    walkIntegral f (SimpleGraph.Walk.nil : D.Walk u u) = 0 := rfl

@[simp] theorem walkIntegral_cons (f : V → V → ℤ) {u w z : V} (edge : D.Adj u w)
    (p : D.Walk w z) : walkIntegral f (p.cons edge) = f u w + walkIntegral f p := rfl

@[simp] theorem walkIntegral_append (f : V → V → ℤ) {u w z : V} (p : D.Walk u w) (q : D.Walk w z) :
    walkIntegral f (p.append q) = walkIntegral f p + walkIntegral f q := by
  simp [walkIntegral, Walk.darts_append]

theorem walkIntegral_eq_of_potential {f : V → V → ℤ} (height : V → ℤ)
    (edge : ∀ ⦃u w⦄, D.Adj u w → f u w = height w - height u) {u w : V} (p : D.Walk u w) :
    walkIntegral f p = height w - height u := by
  induction p with
  | nil => simp
  | cons adj _ ih =>
    rw [walkIntegral_cons, edge adj, ih]
    omega

/-- A walk between distinct link sides in the punctured graph would produce
a loop whose signed crossing is one or minus one. -/
theorem linkCrossing_same_side_of_reachable {x u w : V} {T : Set V}
    (closed : ∀ q : D.Walk x x, walkIntegral (linkCrossing x T) q = 0)
    (xu : D.Adj x u) (xw : D.Adj x w)
    (path : (D.induce ({x} : Set V)ᶜ).Reachable
      ⟨u, by simpa using xu.ne.symm⟩ ⟨w, by simpa using xw.ne.symm⟩) :
    u ∈ T ↔ w ∈ T := by
  let drop : D.induce ({x} : Set V)ᶜ →g D := (SimpleGraph.Embedding.induce (G := D) _).toHom
  have avoid {a b : ↑(({x} : Set V)ᶜ)} (p : (D.induce ({x} : Set V)ᶜ).Walk a b) :
      walkIntegral (linkCrossing x T) (p.map drop) = 0 := by
    induction p with
    | nil => rfl
    | @cons a b c e _ ih =>
      change walkIntegral (linkCrossing x T) ((SimpleGraph.Walk.cons (drop.map_adj e) _)) = 0
      rw [walkIntegral_cons, ih, add_zero]
      change linkCrossing x T a.val b.val = 0
      exact linkCrossing_off_vertex T (fun eq => a.property (Set.mem_singleton_iff.mpr eq))
        (fun eq => b.property (Set.mem_singleton_iff.mpr eq))
  obtain ⟨p⟩ := path
  let q : D.Walk u w := p.map drop
  have hq : walkIntegral (linkCrossing x T) q = 0 := avoid p
  have sum := closed ((q.append (SimpleGraph.Walk.cons xw.symm .nil)).cons xu)
  simp [hq, linkCrossing, xu.ne.symm, xw.ne.symm] at sum
  exact (crossingNumber_eq_zero_iff T u w).mp (by unfold crossingNumber; omega)

/-- If all chosen directions lie in the same punctured component and the
link has zero periods, its crossing is exactly the cut of that component. -/
theorem linkCrossing_eq_crossingNumber {x u : V} {T : Set V}
    (xu : D.Adj x u) (chosen : u ∈ T)
    (closed : ∀ q : D.Walk x x, walkIntegral (linkCrossing x T) q = 0)
    (C : D.ComponentCompl ({x} : Set V))
    (inC : u ∈ C)
    (allChosen : T ⊆ C.supp) {a b : V} (edge : D.Adj a b) :
    linkCrossing x T a b = crossingNumber C.supp a b := by
  classical
  have notX : x ∉ C.supp := fun ⟨hx,_⟩ => hx (Set.mem_singleton x)
  have same {w : V} (xw : D.Adj x w) : w ∈ T ↔ w ∈ C.supp := by
    refine ⟨fun h => allChosen h, fun hw => ?_⟩
    obtain ⟨_,hu⟩ := inC
    obtain ⟨_,hw⟩ := hw
    have path := ConnectedComponent.eq.mp (hu.trans hw.symm)
    exact (linkCrossing_same_side_of_reachable closed xu xw path).mp chosen
  have sameValue {w : V} (xw : D.Adj x w) : cutValue T w = cutValue C.supp w := by
    simp only [cutValue, same xw]
  have zero : cutValue C.supp x = 0 := by simp [cutValue, notX]
  by_cases ha : a = x
  · subst a
    simp [linkCrossing, crossingNumber, edge.ne.symm, zero, sameValue edge]
  by_cases hb : b = x
  · subst b
    simp [linkCrossing, crossingNumber, ha, zero, sameValue edge.symm]
  rw [linkCrossing_off_vertex T ha hb, eq_comm, crossingNumber_eq_zero_iff]
  exact ⟨fun h => ComponentCompl.mem_of_adj a b h (by simpa using hb) edge,
    fun h => ComponentCompl.mem_of_adj b a h (by simpa using ha) edge.symm⟩

/-- A finite side or a finite complementary side provides a finitely
supported potential for every integral multiple of the cut. -/
theorem finite_potential_of_cut {S : Set V} (small : S.Finite ∨ Sᶜ.Finite) (k : ℤ) :
    ∃ height : V → ℤ, {a | height a ≠ 0}.Finite ∧
      ∀ a b, k * crossingNumber S a b = height b - height a := by
  classical
  rcases small with small | small
  · refine ⟨fun a => k * cutValue S a, small.subset ?_, fun a b => mul_sub _ _ _⟩
    intro a nonzero
    by_contra outside
    exact nonzero (by simp [cutValue, outside])
  · refine ⟨fun a => k * (cutValue S a - 1), small.subset ?_, fun a b => ?_⟩
    · intro a nonzero
      by_contra outside
      have inside : a ∈ S := by simpa using outside
      exact nonzero (by simp [cutValue, inside])
    · simp only [crossingNumber, mul_sub]
      omega

/-- One-endedness turns a component of a vertex link with zero periods
into the coboundary of a finitely supported integral potential. -/
theorem linkCrossing_finite_potential [D.LocallyFinite] (connected : D.Preconnected)
    (oneEnd : Subsingleton D.end) {x u : V} {T : Set V}
    (xu : D.Adj x u) (chosen : u ∈ T)
    (closed : ∀ q : D.Walk x x, walkIntegral (linkCrossing x T) q = 0)
    (C : D.ComponentCompl ({x} : Set V)) (inC : u ∈ C) (allChosen : T ⊆ C.supp)
    (k : ℤ) :
    ∃ height : V → ℤ, {a | height a ≠ 0}.Finite ∧
      ∀ ⦃a b⦄, D.Adj a b → k * linkCrossing x T a b = height b - height a := by
  obtain ⟨height, finite, coboundary⟩ :=
    finite_potential_of_cut (punctured_finite_or_cofinite connected oneEnd C) k
  exact ⟨height, finite, fun _ _ edge => by
    rw [linkCrossing_eq_crossingNumber xu chosen closed C inC allChosen edge, coboundary]⟩

/-- A compactly supported coboundary has zero integral on every sufficiently
long segment between the two tails of a proper line. -/
theorem exists_zero_interval_of_finite_potential {f : V → V → ℤ}
    (stationary : ∀ a, f a a = 0) (height : V → ℤ) (finite : {a | height a ≠ 0}.Finite)
    (edge : ∀ ⦃u w⦄, D.Adj u w → f u w = height w - height u) (line : ProperLine D) :
    ∃ N : ℕ, ∀ (a : ℤ) (n : ℕ), N ≤ a.natAbs → N ≤ (a + n).natAbs →
      ((List.range n).map (fun i : ℕ => f (line.atV (a + i)) (line.atV (a + i + 1)))).sum = 0 := by
  classical
  have integrate (a : ℤ) (n : ℕ) :
      ((List.range n).map (fun i : ℕ => f (line.atV (a + i)) (line.atV (a + i + 1)))).sum =
        height (line.atV (a + n)) - height (line.atV a) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ,List.map_append,List.sum_append,ih,List.map_singleton,List.sum_singleton]
      have step := (line.step (a + n)).elim (fun eq => by rw [← eq, stationary, sub_self])
        (fun adj => edge adj)
      rw [step, show a + ((n+1 : ℕ) : ℤ) = a + n + 1 by omega]
      omega
  obtain ⟨N, escape⟩ := line.escape finite.toFinset
  have vanish (i : ℤ) (hi : N ≤ i.natAbs) : height (line.atV i) = 0 := by
    by_contra nonzero
    exact escape i hi (finite.mem_toFinset.mpr nonzero)
  exact ⟨N, fun a n ha hb => by rw [integrate, vanish a ha, vanish (a+n) hb, sub_self]⟩

end WellNestedWordProblem.GraphEnds

#print axioms WellNestedWordProblem.GraphEnds.punctured_finite_or_cofinite
#print axioms WellNestedWordProblem.GraphEnds.linkCrossing_same_side_of_reachable
#print axioms WellNestedWordProblem.GraphEnds.linkCrossing_finite_potential
#print axioms WellNestedWordProblem.GraphEnds.exists_zero_interval_of_finite_potential

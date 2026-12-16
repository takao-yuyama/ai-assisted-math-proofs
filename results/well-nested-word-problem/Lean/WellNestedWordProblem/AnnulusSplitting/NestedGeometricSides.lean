import WellNestedWordProblem.AnnulusSplitting.NestedVertexOrbit

/-! Strictly nested vertex shores of disjoint axes determine strictly
separated geometric sides, including the boundary of the inner side. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open MullerSchupp.CenterGeometry (Marking)

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusNestedGeometricSides {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G}

/-- The two open sides and their common trace exhaust the cover. -/
theorem compl_cutGeodesicSide_eq_trace_union {a : G} {U : Set (V × Geometry.Schreier.Vertex a)}
    (p : CutEdge v a U → EdgePosition) (dim : ∀ F ∈ K.faces, F.card ≤ 3) (i : Bool) :
    (cutGeodesicSide v a p i)ᶜ = cutGeodesicTrace v a p ∪ cutGeodesicSide v a p (!i) := by
  have cover := compl_cutGeodesicTrace_eq_sides v a p dim
  have apart : Disjoint (cutGeodesicSide v a p i) (cutGeodesicSide v a p (!i)) := by
    cases i
    · exact (disjoint_cutGeodesicSides v a p).symm
    · exact disjoint_cutGeodesicSides v a p
  ext z
  constructor
  · intro hz
    by_cases hit : z ∈ cutGeodesicTrace v a p
    · exact Or.inl hit
    · have other := (show z ∈ (cutGeodesicTrace v a p)ᶜ from hit)
      rw [cover] at other
      refine Or.inr ?_
      cases i
      · exact other.resolve_right hz
      · exact other.resolve_left hz
  · rintro (hit | other) onSide
    · exact cutGeodesicSide_subset_compl v a p i onSide hit
    · exact Set.disjoint_left.mp apart onSide other

/-- The closure of either open side includes every point on the trace. -/
theorem closure_cutGeodesicSide_eq_compl_opposite {a : G} {U : Set (V × Geometry.Schreier.Vertex a)}
    (p : CutEdge v a U → EdgePosition) (dim : ∀ F ∈ K.faces, F.card ≤ 3) (i : Bool) :
    closure (cutGeodesicSide v a p i) = (cutGeodesicSide v a p (!i))ᶜ := by
  rw [compl_cutGeodesicSide_eq_trace_union p dim, Bool.not_not]
  refine Subset.antisymm (closure_minimal subset_union_right ?_) (union_subset ?_ subset_closure)
  · rw [← show (cutGeodesicSide v a p (!i))ᶜ = cutGeodesicTrace v a p ∪ cutGeodesicSide v a p i by
      simpa only [Bool.not_not] using compl_cutGeodesicSide_eq_trace_union p dim (!i)]
    exact (isOpen_cutGeodesicSide v a p dim (!i)).isClosed_compl
  · intro z onTrace
    simpa only [univ_inter] using
      mem_closure_open_inter_cutGeodesicSide v a p dim i isOpen_univ onTrace (mem_univ z)

set_option maxHeartbeats 800000 in
/-- A strict vertex-shore inclusion between disjoint axes places
the closure of the inner geometric side in the outer open side. -/
theorem LocallyShortestAxis.closure_side_subset_of_strict_vertexSide {a b : G}
    (A : LocallyShortestAxis v a) (B : LocallyShortestAxis v b)
    (ambient : (liftedGraph v (1 : G)).Preconnected) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (apart : Disjoint A.trace B.trace) (i j : Bool)
    (included : B.vertexSide j ⊆ A.vertexSide i)
    (strict : ¬ A.vertexSide i ⊆ B.vertexSide j) : closure (B.side j) ⊆ A.side i := by
  have disjointSide (s : Bool) : Disjoint (A.side s) (A.side (!s)) := by
    cases s
    · exact (disjoint_cutGeodesicSides v 1 A.positions).symm
    · exact disjoint_cutGeodesicSides v 1 A.positions
  have shoreOn (s : Bool) (sub : B.trace ⊆ A.side s) :
      ∃ t, A.side (!s) ⊆ B.side t :=
    exists_cutGeodesicSide_of_preconnected v 1 B.positions dim
      (A.pathConnected_side ambient (!s)).isConnected.2
      (fun _ onA onB => Set.disjoint_left.mp (disjointSide s) (sub onB) onA)
  have vertices (s t : Bool) (sub : A.side s ⊆ B.side t) : A.vertexSide s ⊆ B.vertexSide t :=
    fun x hx => (vertex_mem_cutGeodesicSide_iff v 1 B.positions t x).mp
      (sub ((vertex_mem_cutGeodesicSide_iff v 1 A.positions s x).mpr hx))
  have nonempty {c : G} (C : LocallyShortestAxis v c) (s : Bool) : (C.vertexSide s).Nonempty := by
    cases s
    · exact ⟨C.edge.val.2, C.edge.property.2.2⟩
    · exact ⟨C.edge.val.1, C.edge.property.2.1⟩
  obtain ⟨s, onSide⟩ := exists_cutGeodesicSide_of_preconnected v 1 A.positions dim
    (isPathConnected_cutGeodesicTrace v 1 B.positions ⟨B.edge⟩ B.connected).isConnected.2
    (fun _ onB onA => Set.disjoint_left.mp apart onA onB)
  have onInner : B.trace ⊆ A.side i := by
    by_cases same : s = i
    · exact same ▸ onSide
    · have opp : s = !i := by cases s <;> cases i <;> simp_all
      obtain ⟨t, intoB⟩ := shoreOn (!i) (opp ▸ onSide)
      simp only [Bool.not_not] at intoB
      have sameB : t = j := by
        by_contra other
        have opposite : t = !j := by cases t <;> cases j <;> simp_all
        obtain ⟨x, hx⟩ := nonempty B j
        have hit := vertices i t intoB (included hx)
        rw [opposite, B.vertexSide_not] at hit
        exact hit hx
      exact (strict (vertices i j (sameB ▸ intoB))).elim
  obtain ⟨t, outside⟩ := shoreOn i onInner
  have oppB : t = !j := by
    by_contra other
    have same : t = j := by cases t <;> cases j <;> simp_all
    obtain ⟨y, hy⟩ := nonempty A (!i)
    have hit := included (vertices (!i) j (same ▸ outside) hy)
    rw [A.vertexSide_not] at hy
    exact hy hit
  have closed := closure_mono (show A.side (!i) ⊆ B.side (!j) from oppB ▸ outside)
  rw [closure_cutGeodesicSide_eq_compl_opposite A.positions dim,
    closure_cutGeodesicSide_eq_compl_opposite B.positions dim, Bool.not_not, Bool.not_not] at closed
  have inner : B.side j ⊆ A.side i := compl_subset_compl.mp closed
  rw [closure_cutGeodesicSide_eq_compl_opposite B.positions dim,
    compl_cutGeodesicSide_eq_trace_union B.positions dim, Bool.not_not]
  exact union_subset onInner inner

set_option maxHeartbeats 800000 in
/-- Consecutive disjoint translates have geometric sides nested with
their boundary included, when the translating poles lie on opposite
sides of the reference axis. -/
theorem LocallyShortestAxis.exists_deck_translate_with_closure_side_subset {T : Type}
    {ev : T → G} {m : Marking ev} {a g : G}
    (A : LocallyShortestAxis v a) (P : AxisPoles m a) (H : AxisPoles m g)
    (ambient : (liftedGraph v (1 : G)).Preconnected) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ) (apart : Disjoint P.points H.points)
    (i : Bool) (positive : H.positive ∈ A.idealSide m i) (negative : H.negative ∈ A.idealSide m (!i))
    (disjoint : Disjoint A.trace (v.mapTotalSheet (translateIdentity g⁻¹) ⁻¹' A.trace)) :
    ∃ B : LocallyShortestAxis v (MulAut.conj g a),
      B.trace = v.mapTotalSheet (translateIdentity g⁻¹) ⁻¹' A.trace ∧
      B.vertexSide i = A.vertexSideOrbit g i 1 ∧ closure (B.side i) ⊆ A.side i := by
  obtain ⟨B, shore, trace, _⟩ := A.exists_deck_translate_with_shore δ hyp dim g
  have side : B.vertexSide i = A.vertexSideOrbit g i 1 := by
    change B.vertexSide i = translateVertex (g ^ (1 : ℤ))⁻¹ ⁻¹' A.vertexSide i
    rw [zpow_one]
    exact A.vertexSide_eq_of_deck_shore B g shore i
  have threshold :=
    A.vertexSideOrbit_last_of_disjoint_translate P H ambient dim δ hyp apart i positive negative disjoint
  have inner : B.vertexSide i ⊆ A.vertexSide i := by
    rw [side, ← A.vertexSideOrbit_zero g i]
    intro x hx
    obtain ⟨last, ends⟩ := threshold x
    exact (ends 0).mpr (zero_le_one.trans ((ends 1).mp hx))
  have outer : ¬ A.vertexSide i ⊆ B.vertexSide i := by
    rw [side, ← A.vertexSideOrbit_zero g i]
    intro included
    let x := A.edge.val.1
    obtain ⟨last, ends⟩ := threshold x
    have moved (k : ℤ) : vertexDeckPower g (-last) x ∈ A.vertexSideOrbit g i k ↔ k ≤ 0 := by
      have equiv := A.vertexSideOrbit_shift g i (k + last) (-last) x
      rw [show k + last + -last = k by omega] at equiv
      rw [equiv, ends]
      omega
    exact (by decide : ¬ (1 : ℤ) ≤ 0) ((moved 1).mp (included ((moved 0).mpr le_rfl)))
  exact ⟨B, trace, side, A.closure_side_subset_of_strict_vertexSide B ambient dim
    (trace.symm ▸ disjoint) i i inner outer⟩

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestAxis.closure_side_subset_of_strict_vertexSide
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestAxis.exists_deck_translate_with_closure_side_subset

import WellNestedWordProblem.AnnulusSplitting.CutTraceProjection
import WNGraphIntegerTails

/-! Integer coordinates on the lifted cut use a lift of each crossed
edge in the cyclic quotient. The resulting graph is a finite-width strip. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set SimpleGraph WellNestedWordProblem.GraphEnds WNExternal.OpenAI.Polyhedron

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusIntegerCoordinates {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [DecidableEq V] [Group G] {K : AbstractSimplicialComplex V}
variable (v : Voltage K G) (a : G) {S : Set (V × Geometry.Schreier.Vertex a)}

theorem projectRegularCutEdge_surjective :
    Function.Surjective (projectRegularCutEdge v a (S := S)) :=
  mapSheetCutEdge_surjective v (identityCosetToCoset a) (identityCosetToCoset_equivariant a)
    (identityCosetToCoset_onto a)

theorem translateRegularMidpointGraph_exponent_injective
    (live : Function.Injective (fun z : ℤ => a^z)) (e : RegularCutEdge v a S) :
    Function.Injective (fun n : ℤ => translateRegularMidpointGraph v a S n e) := by
  intro i j equal
  have free (s : Geometry.Schreier.Vertex (1 : G)) (same : translateIdentity (a^i) s = translateIdentity (a^j) s) :
      i = j := by
    induction s using Quotient.inductionOn with
    | _ s =>
      change Geometry.Schreier.vertex 1 (a^i*s) = Geometry.Schreier.vertex 1 (a^j*s) at same
      exact live (mul_right_cancel (identityCoset_injective same))
  exact free e.val.1.2 (congrArg (fun f : RegularCutEdge v a S => f.val.1.2) equal)

private def regularCutEdgeRepresentative (q : CutEdge v a S) : RegularCutEdge v a S :=
  (projectRegularCutEdge_surjective v a q).choose

private theorem representative_projects (q : CutEdge v a S) :
    projectRegularCutEdge v a (regularCutEdgeRepresentative v a q) = q :=
  (projectRegularCutEdge_surjective v a q).choose_spec

/-- A crossed edge in the regular cover specifies its downstairs edge
and one integral displacement from the chosen lift. -/
def regularCutEdgeIntegerEquiv (live : Function.Injective (fun z : ℤ => a^z)) :
    (ℤ × CutEdge v a S) ≃ RegularCutEdge v a S := by
  let f (n : ℤ × CutEdge v a S) := translateRegularMidpointGraph v a S n.1
    (regularCutEdgeRepresentative v a n.2)
  have projects (n : ℤ × CutEdge v a S) : projectRegularCutEdge v a (f n) = n.2 :=
    (projectRegularCutEdge_translate v a _ _).trans (representative_projects v a n.2)
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro ⟨i,p⟩ ⟨j,q⟩ equal
    have same : p = q := (projects (i,p)).symm.trans ((congrArg (projectRegularCutEdge v a) equal).trans
      (projects (j,q)))
    subst q
    have sameExponent := translateRegularMidpointGraph_exponent_injective v a live
      (regularCutEdgeRepresentative v a p) equal
    exact Prod.ext sameExponent rfl
  · intro e
    let q := projectRegularCutEdge v a e
    obtain ⟨n,hit⟩ := exists_translate_of_projectRegularCutEdge_eq v a (representative_projects v a q)
    exact ⟨(n,q),hit⟩

variable (live : Function.Injective (fun z : ℤ => a^z))

theorem regularCutEdgeIntegerEquiv_shift (k : ℤ) (x : ℤ × CutEdge v a S) :
    regularCutEdgeIntegerEquiv v a live (k+x.1,x.2) =
      translateRegularMidpointGraph v a S k (regularCutEdgeIntegerEquiv v a live x) :=
  translateRegularMidpointGraph_apply_add v a k x.1 (regularCutEdgeRepresentative v a x.2)

theorem project_regularCutEdgeIntegerEquiv (x : ℤ × CutEdge v a S) :
    projectRegularCutEdge v a (regularCutEdgeIntegerEquiv v a live x) = x.2 :=
  (projectRegularCutEdge_translate v a _ _).trans (representative_projects v a x.2)

/-- The midpoint graph in coordinates with one finite layer for each integer. -/
abbrev regularMidpointStrip : SimpleGraph (ℤ × CutEdge v a S) :=
  (regularMidpointGraph v a S).comap (regularCutEdgeIntegerEquiv v a live)

abbrev regularMidpointStripIso :
    regularMidpointStrip v a (S := S) live ≃g regularMidpointGraph v a S :=
  SimpleGraph.Iso.comap (regularCutEdgeIntegerEquiv v a live) (regularMidpointGraph v a S)

theorem regularMidpointStrip_shift (k : ℤ) {x y : ℤ × CutEdge v a S}
    (adjacent : (regularMidpointStrip v a live).Adj x y) :
    (regularMidpointStrip v a live).Adj (k+x.1,x.2) (k+y.1,y.2) := by
  change (regularMidpointGraph v a S).Adj (regularCutEdgeIntegerEquiv v a live (k+x.1,x.2))
    (regularCutEdgeIntegerEquiv v a live (k+y.1,y.2))
  rw [regularCutEdgeIntegerEquiv_shift,regularCutEdgeIntegerEquiv_shift]
  exact (translateRegularMidpointGraph v a S k).map_adj adjacent

variable [Fintype V]

@[instance_reducible]
def regularMidpointGraphLocallyFinite : (regularMidpointGraph v a S).LocallyFinite := by
  classical
  let D := liftedGraph v (1 : G)
  let _ := graphLocallyFinite v (1 : G)
  intro e
  let A := ({e.val.1} : Set (V × Geometry.Schreier.Vertex (1 : G))).prod (D.neighborSet e.val.2)
  let B := (D.neighborSet e.val.1).prod ({e.val.2} : Set (V × Geometry.Schreier.Vertex (1 : G)))
  have finiteA : A.Finite := (finite_singleton _).prod (Set.toFinite _)
  have finiteB : B.Finite := (Set.toFinite _).prod (finite_singleton _)
  apply Set.Finite.fintype
  apply (finiteA.union finiteB).of_injOn (f := fun d : RegularCutEdge v a S => d.val) _
    Subtype.val_injective.injOn
  intro d neighbor
  rcases neighbor with ⟨same,adj,_⟩ | ⟨same,adj,_⟩
  · exact Or.inl ⟨same.symm,adj⟩
  · exact Or.inr ⟨adj,same.symm⟩

@[instance_reducible]
def regularMidpointStripLocallyFinite : (regularMidpointStrip v a (S := S) live).LocallyFinite := by
  let _ := regularMidpointGraphLocallyFinite v a (S := S)
  intro z
  exact Fintype.ofEquiv _ ((regularMidpointStripIso v a live).mapNeighborSet z).symm

/-- The integer-coordinate model has exactly two graph ends. -/
theorem regularMidpointStrip_two_ends
    (cut : FiniteCut (liftedGraph v a) S) (connected : (regularMidpointGraph v a S).Preconnected)
    (e : RegularCutEdge v a S) :
    Nontrivial (regularMidpointStrip v a (S := S) live).end ∧
      ¬ ∃ f : Fin 3 → (regularMidpointStrip v a (S := S) live).end, Function.Injective f := by
  let _ : Finite (CutEdge v a S) := cut.finite_crossingEdges.to_subtype
  let _ : Nonempty (CutEdge v a S) := ⟨projectRegularCutEdge v a e⟩
  let _ := regularMidpointStripLocallyFinite v a (S := S) live
  let I := regularMidpointStripIso v a (S := S) live
  have preconnected := connected.map I.symm.toHom I.symm.surjective
  exact ⟨nontrivial_end_of_finite_cut preconnected
    (integer_strip_finite_cut _ (regularMidpointStrip_shift v a live)),
    integer_strip_has_at_most_two_ends _ preconnected (regularMidpointStrip_shift v a live)⟩

omit [Fintype V] in
/-- Past a finite obstacle, midpoint walks in each sign
of the cyclic coordinate can be joined inside the same component. -/
theorem exists_regular_midpoint_tails_avoiding
    (cut : FiniteCut (liftedGraph v a) S) (connected : (regularMidpointGraph v a S).Preconnected)
    (e : RegularCutEdge v a S) {F : Set (RegularCutEdge v a S)} (small : F.Finite) :
    let coord := regularCutEdgeIntegerEquiv v a (S := S) live
    ∃ R : ℤ, 0 ≤ R ∧ ∀ x y : ℤ × CutEdge v a S,
      ((R ≤ x.1 ∧ R ≤ y.1) ∨ (x.1 ≤ -R ∧ y.1 ≤ -R)) →
        ∃ w : (regularMidpointGraph v a S).Walk (coord x) (coord y),
          ∀ z ∈ w.support, z ∉ F := by
  dsimp only
  let _ : Finite (CutEdge v a S) := cut.finite_crossingEdges.to_subtype
  let _ : Nonempty (CutEdge v a S) := ⟨projectRegularCutEdge v a e⟩
  let I := regularMidpointStripIso v a (S := S) live
  have preconnected : (regularMidpointStrip v a (S := S) live).Preconnected :=
    connected.map I.symm.toHom I.symm.surjective
  obtain ⟨R,nonnegative,tails⟩ := exists_integer_tails_avoiding _ preconnected
    (regularMidpointStrip_shift v a live) (small.preimage I.injective.injOn)
  refine ⟨R,nonnegative,fun x y sign => ?_⟩
  obtain ⟨w,avoid⟩ := tails x y sign
  refine ⟨w.map I.toHom,fun z hz => ?_⟩
  have mapped : z ∈ (w.map I.toHom).support := hz
  rw [Walk.support_map] at mapped
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp mapped
  exact avoid u hu

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.exists_regular_midpoint_tails_avoiding

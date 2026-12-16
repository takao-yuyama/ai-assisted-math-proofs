import WellNestedWordProblem.AnnulusSplitting.LiftedTrack

/-! A pair of cyclic projections has finite common fibres when the
corresponding cyclic subgroups have trivial intersection. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WNExternal.OpenAI.Polyhedron

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusPeriodicOverlap {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [DecidableEq V] [Group G] {K : AbstractSimplicialComplex V}
variable (v : Voltage K G) (a b : G)

/-- If the cyclic subgroups have trivial intersection, the two
projections together recover a vertex of the identity cover. -/
theorem identityGraphToCoset_pair_injective
    (trivial : ∀ m n : ℤ, a ^ m = b ^ n → a ^ m = 1) :
    Function.Injective (fun x => (identityGraphToCoset v a x,identityGraphToCoset v b x)) := by
  intro x y eq
  obtain ⟨m,eqA⟩ := same_fiber_translate (congrArg Prod.fst eq)
  obtain ⟨n,eqB⟩ := same_fiber_translate (congrArg Prod.snd eq)
  obtain ⟨i,s⟩ := x
  induction s using Quotient.inductionOn with
  | _ z =>
    have same : a ^ m * z = b ^ n * z := identityCoset_injective (congrArg Prod.snd (eqA.symm.trans eqB))
    rw [trivial m n (mul_right_cancel same),translateVertex_one] at eqA
    exact eqA.symm

theorem finite_inter_of_finite_cyclic_images
    (trivial : ∀ m n : ℤ, a ^ m = b ^ n → a ^ m = 1)
    {A B : Set (V × Geometry.Schreier.Vertex (1 : G))}
    (finiteA : (identityGraphToCoset v a '' A).Finite) (finiteB : (identityGraphToCoset v b '' B).Finite) :
    (A ∩ B).Finite := by
  apply (finiteA.prod finiteB).of_injOn
    (f := fun x => (identityGraphToCoset v a x,identityGraphToCoset v b x))
    _ (identityGraphToCoset_pair_injective v a b trivial).injOn
  intro x hx
  exact ⟨mem_image_of_mem _ hx.1,mem_image_of_mem _ hx.2⟩

theorem image_frontier_regularCutSide_finite {S : Set (V × Geometry.Schreier.Vertex a)}
    (cut : FiniteCut (liftedGraph v a) S) :
    (identityGraphToCoset v a '' frontier (liftedGraph v 1) (regularCutSide v a S)).Finite := by
  apply cut.finiteFrontier.subset
  rintro _ ⟨x,⟨y,edge,across⟩,rfl⟩
  exact ⟨identityGraphToCoset v a y,(identityGraphToCoset v a).map_adj edge,across⟩

/-- The boundaries of two lifted finite cuts have finite intersection
when their periods have no common nonidentity power. -/
theorem finite_frontier_inter_regularCutSides
    (trivial : ∀ m n : ℤ, a ^ m = b ^ n → a ^ m = 1)
    {S : Set (V × Geometry.Schreier.Vertex a)} {T : Set (V × Geometry.Schreier.Vertex b)}
    (left : FiniteCut (liftedGraph v a) S) (right : FiniteCut (liftedGraph v b) T) :
    (frontier (liftedGraph v 1) (regularCutSide v a S) ∩
      frontier (liftedGraph v 1) (regularCutSide v b T)).Finite :=
  finite_inter_of_finite_cyclic_images v a b trivial
    (image_frontier_regularCutSide_finite v a left) (image_frontier_regularCutSide_finite v b right)

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.finite_frontier_inter_regularCutSides

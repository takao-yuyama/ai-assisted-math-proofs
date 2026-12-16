import WellNestedWordProblem.RelativeSurfaceMaps.AtlasFiniteBases

namespace WellNestedWordProblem.RelativeSurfaceMaps.Refinement
open MullerSchupp.GroupTree WellNestedWordProblem.BassSerre WellNestedWordProblem.BassSerre.CyclicVertex WNPlane.FreeFactors
open WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree WellNestedWordProblem.RelativeSurfaceMaps.CyclicDirections WellNestedWordProblem.RelativeSurfaceMaps.LeafQuotients
open WellNestedWordProblem.GraphPair.Whitehead
attribute [local instance] WNPlane.projectInstance

variable (B : Type) [Fintype B] [DecidableEq B]

/-- An actual cyclic tree of a finite rank free group, with the
peripheral coordinates at its noncyclic vertices. Each index-one
terminal center must be one of the finitely many named centers. -/
structure CyclicDecomposition (m : ℕ) where
  V : Type
  tree : Rooted V
  act : Action (FreeGroup B) V tree
  atlas : Atlas act
  X : Orbit act → Type
  finiteBasis : ∀ o, Fintype (X o)
  decideBasis : ∀ o, DecidableEq (X o)
  basis : ∀ o, Fix act (atlas.domain.point o) ≃* FreeGroup (X o)
  nonabelian : ∀ o : atlas.Old, ¬ IsMulCommutative (Fix act (atlas.domain.point o.val))
  nonisolated : ∀ c : atlas.Center, Nonempty (Ports atlas.domain c.val)
  markedCenters : Fin m → atlas.Center
  reduced : ∀ c : atlas.Center, degree atlas c = 1 →
    Proper atlas c ∨ c ∈ Set.range markedCenters
  distinct : atlas.DistinctCenters

variable {B} {m : ℕ}

def CyclicDecomposition.strictStep (u w : CyclicDecomposition B m) : Prop :=
  edgeSupport u.act ⊆ edgeSupport w.act ∧
  (∀ H, Elliptic w.act H → Elliptic u.act H) ∧
  ∃ (v : u.V) (old : u.atlas.side (orbitOf u.act v) = true),
    ¬ Elliptic w.act (Fix u.act v) ∧
    (let _ := u.decideBasis (orbitOf u.act v)
     ¬ HasFreeSplitting (fun p =>
       ((u.basis (orbitOf u.act v)) (u.atlas.rim ⟨_,old⟩ p)).toWord))

private theorem no_sequence (D : ℕ → CyclicDecomposition B m)
    (step : ∀ i, (D i).strictStep (D (i+1))) : False := by
  let _ : ∀ i o, Fintype ((D i).X o) := fun i => (D i).finiteBasis
  let _ : ∀ i o, DecidableEq ((D i).X o) := fun i => (D i).decideBasis
  exact no_atlas_chain_of_rank (fun i => (D i).V) (fun i => (D i).tree) (fun i => (D i).act)
    (fun i => (D i).atlas) (fun i => (D i).X) (fun i => (D i).basis)
    (fun i => (D i).nonabelian) (fun i => (D i).nonisolated)
    (fun i => (D i).markedCenters) (fun i => (D i).reduced)
    (fun i => (D i).distinct) (fun i => (step i).1) (fun i => (step i).2.1)
    (fun i => (step i).2.2)

theorem exists_terminal_of_no_sequence {S : Type*} (start : S) (step : S → S → Prop)
    (finite : ∀ seq : ℕ → S, (∀ i, step (seq i) (seq (i+1))) → False) :
    ∃ last, Relation.ReflTransGen step start last ∧ ¬ ∃ next, step last next := by
  classical
  by_contra! successors
  let Reach := {s : S // Relation.ReflTransGen step start s}
  have choices (u : Reach) : ∃ w : Reach, step u.val w.val := by
    obtain ⟨w,hw⟩ := successors u.val u.property
    exact ⟨⟨w,u.property.tail hw⟩,hw⟩
  let advance (u : Reach) := (choices u).choose
  let seq : ℕ → Reach := Nat.rec ⟨start,.refl⟩ (fun _ u => advance u)
  apply finite (fun i => (seq i).val)
  exact fun i => (choices (seq i)).choose_spec

/-- An initial cyclic decomposition reaches a terminal one under any
specified sequence of allowed choices. Here the choices may be any
subrelation of strict steps, so one can require preservation of
additional data at each choice. -/
theorem exists_terminal (start : CyclicDecomposition B m)
    (step : CyclicDecomposition B m → CyclicDecomposition B m → Prop)
    (isStrict : ∀ ⦃u w⦄, step u w → u.strictStep w) :
    ∃ last, Relation.ReflTransGen step start last ∧ ¬ ∃ next, step last next :=
  exists_terminal_of_no_sequence start step (fun seq h => no_sequence seq (fun i => isStrict (h i)))

#print axioms exists_terminal
end WellNestedWordProblem.RelativeSurfaceMaps.Refinement

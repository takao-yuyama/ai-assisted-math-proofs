import WellNestedWordProblem.RelativeSurfaceMaps.MatchedIncidences
import WellNestedWordProblem.RelativeSurfaceMaps.RetainedPeripherals

/-! The copy scheme of Wilton's rigid-vertex improvement as a partial
matching on an actual cyclic tree. A rigid copy omits one incidence;
every edge and every peripheral vertex has the full degree. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies

open Function MullerSchupp.GroupTree WellNestedWordProblem.BassSerre WellNestedWordProblem.BassSerre.CyclicVertex
attribute [local instance] WNPlane.projectInstance
attribute [local instance] Classical.propDecidable
open scoped BigOperators

noncomputable section

variable {G V : Type} [Group G] {t : Rooted V} {a : Action G V t} (d : Domain a)
variable [Fintype (Orbit a)] [Fintype (EdgeClass a)]

local instance instFintypePorts_wNWiltonRigidReplacement (o : Orbit a) : Fintype (Ports d o) := Fintype.ofFinite _

variable (rigid : Orbit a → Prop)

abbrev RigidVertex := {o : Orbit a // rigid o}
abbrev incidence (o : RigidVertex rigid) := Ports d o.val

/-- The full degree of the replacement is the same over every edge. -/
abbrev fullDegree : ℕ := degree (incidence d rigid)

/-- Rigid vertices are copied for each choice of an omitted incidence.
The other vertices are copied with the full degree. -/
def vertexCopies (o : Orbit a) : Type :=
  if h : rigid o then Copy (incidence d rigid) ⟨o, h⟩ else Fin (fullDegree d rigid)

def rigidCopies (o : Orbit a) (h : rigid o) :
    vertexCopies d rigid o ≃ Copy (incidence d rigid) ⟨o, h⟩ :=
  Equiv.cast (dite_eq_left h)

def wholeCopies (o : Orbit a) (h : ¬ rigid o) :
    vertexCopies d rigid o ≃ Fin (fullDegree d rigid) :=
  Equiv.cast (dite_eq_right h)

instance vertexCopies_finite (o : Orbit a) : Finite (vertexCopies d rigid o) := by
  by_cases h : rigid o
  · exact Finite.of_injective (rigidCopies d rigid o h) (rigidCopies d rigid o h).injective
  · exact Finite.of_injective (wholeCopies d rigid o h) (wholeCopies d rigid o h).injective

/-- A lift of an edge lands at a copy which retains this incidence. -/
def atIncidence (o : Orbit a) (p : Ports d o) (i : Fin (fullDegree d rigid)) : vertexCopies d rigid o :=
  if h : rigid o then (rigidCopies d rigid o h).symm (endAt (incidence d rigid) ⟨o, h⟩ p i)
  else (wholeCopies d rigid o h).symm i

theorem atIncidence_injective (o : Orbit a) (p : Ports d o) : Injective (atIncidence d rigid o p) := by
  intro i j same
  by_cases h : rigid o
  · have copy (s : Fin (fullDegree d rigid)) :
        atIncidence d rigid o p s =
          (rigidCopies d rigid o h).symm (endAt (incidence d rigid) ⟨o, h⟩ p s) :=
      dite_eq_left h
    rw [copy i, copy j] at same
    exact (ends (incidence d rigid) ⟨o, h⟩ p).1 ((rigidCopies d rigid o h).symm.injective same)
  · have copy (s : Fin (fullDegree d rigid)) :
        atIncidence d rigid o p s = (wholeCopies d rigid o h).symm s :=
      dite_eq_right h
    rw [copy i, copy j] at same
    exact (wholeCopies d rigid o h).symm.injective same

theorem atIncidence_rigid_iff (o : Orbit a) (h : rigid o) (p : Ports d o) (c : vertexCopies d rigid o) :
    c ∈ Set.range (atIncidence d rigid o p) ↔ (rigidCopies d rigid o h c).1 ≠ p := by
  have eq (i : Fin (fullDegree d rigid)) :
      atIncidence d rigid o p i = (rigidCopies d rigid o h).symm
        (endAt (incidence d rigid) ⟨o,h⟩ p i) := dite_eq_left h
  change (∃ i, atIncidence d rigid o p i = c) ↔ _
  simp_rw [eq, Equiv.symm_apply_eq]
  exact (ends (incidence d rigid) ⟨o, h⟩ p).2 (rigidCopies d rigid o h c)

theorem atIncidence_whole_surjective (o : Orbit a) (h : ¬ rigid o) (p : Ports d o) :
    Surjective (atIncidence d rigid o p) := by
  intro c
  refine ⟨wholeCopies d rigid o h c, ?_⟩
  calc
    _ = (wholeCopies d rigid o h).symm (wholeCopies d rigid o h c) := dite_eq_right h
    _ = c := (wholeCopies d rigid o h).symm_apply_apply c

/-- The incidence copies determine the endpoints of every edge in
the replacement without selecting an orientation of any loop. -/
def replacement : PartialMatching d where
  VertexCopy := vertexCopies d rigid
  EdgeCopy _ := Fin (fullDegree d rigid)
  left q := atIncidence d rigid (sourceOrbit d q) (.inl ⟨q, rfl⟩)
  right q := atIncidence d rigid (targetOrbit d q) (.inr ⟨q, rfl⟩)
  left_injective _ := atIncidence_injective d rigid _ _
  right_injective _ := atIncidence_injective d rigid _ _

theorem replacement_exists (no : NoInversion a) :
    Nonempty (Placement (replacement d rigid)) := by
  let _ (q : Orbit a) : Finite ((replacement d rigid).VertexCopy q) := vertexCopies_finite d rigid q
  exact placement_exists no

/-- A rigid vertex of positive weight makes the weighted vertex
count strictly larger than that of a full-degree copy. -/
theorem replacement_increases_vertex_weight
    (two : ∀ r : RigidVertex rigid, 2 ≤ valence (incidence d rigid) r)
    (w : Orbit a → ℕ) (active : ∃ r : RigidVertex rigid, 0 < w r.val) :
    fullDegree d rigid * (∑ o, w o) < ∑ o, Nat.card (vertexCopies d rigid o) * w o := by
  rw [← Fintype.sum_subtype_add_sum_subtype (p := rigid) w,
    ← Fintype.sum_subtype_add_sum_subtype (p := rigid) (fun o => Nat.card (vertexCopies d rigid o) * w o)]
  simp_rw [fun r : RigidVertex rigid => Nat.card_congr (rigidCopies d rigid r.val r.property),
    fun s : {o // ¬ rigid o} => (Nat.card_congr (wholeCopies d rigid s.val s.property)).trans (Nat.card_fin (fullDegree d rigid))]
  exact rank_improvement (incidence d rigid) two
    (fun r => w r.val) (fun s : {o // ¬ rigid o} => w s.val) active

variable (B : Placement (replacement d rigid))

/-- The omitted incidence is absent at the corresponding vertex of
the lifted tree. Every other incidence survives. -/
theorem replacement_left_at_rigid (no : NoInversion a) (q : EdgeClass a)
    (h : rigid (sourceOrbit d q)) (c : vertexCopies d rigid (sourceOrbit d q)) :
    (B.lifted (B.frame (representative d q).src (B.mark _ c))).Adj
      (representative d q).src (representative d q).dst ↔
      (rigidCopies d rigid _ h c).1 ≠ Sum.inl ⟨q, rfl⟩ :=
  (B.left_retains no q c).trans (atIncidence_rigid_iff d rigid _ h _ c)

/-- The same omission criterion at the terminal end. -/
theorem replacement_right_at_rigid (no : NoInversion a) (q : EdgeClass a)
    (h : rigid (targetOrbit d q)) (c : vertexCopies d rigid (targetOrbit d q)) :
    (B.lifted (B.frame (representative d q).dst (B.mark _ c))).Adj
      (representative d q).dst (representative d q).src ↔
      (rigidCopies d rigid _ h c).1 ≠ Sum.inr ⟨q, rfl⟩ :=
  (B.right_retains no q c).trans (atIncidence_rigid_iff d rigid _ h _ c)

/-- Over every base edge there are exactly the full degree's worth
of retained edge orbits. -/
def replacementEdgeOrbits :
    letI := B.edgeAction
    (EdgeClass a × Fin (fullDegree d rigid)) ≃ MulAction.orbitRel.Quotient G B.Edges :=
  (Equiv.sigmaEquivProd _ _).symm.trans B.edgeOrbits

variable {P : Type} [MulAction G P]
variable (site : P → V) (moves : ∀ (g : G) (p : P), site (g • p) = a.act g (site p))

set_option maxHeartbeats 1350000 in
/-- Each original peripheral orbit is lifted with the full degree
when its marked vertex is nonrigid, as for peripheral cyclic vertices
in Wilton's relative decomposition. -/
def replacementPeripheralOrbits (nonrigid : ∀ p : P, ¬ rigid (orbitOf a (site p))) :
    letI := vertexMulAction a
    letI := B.sheetAction
    letI := Peripherals.markedAction site moves B.frame B.frame_move B.keep
    (MulAction.orbitRel.Quotient G P × Fin (fullDegree d rigid)) ≃
      MulAction.orbitRel.Quotient G (Peripherals.Lift (G := G) site moves B.frame B.keep) := by
  letI := vertexMulAction a
  letI := B.sheetAction
  let index (q : MulAction.orbitRel.Quotient G P) := vertexClasses a (Peripherals.locatedOrbit site moves q)
  have clean (q : MulAction.orbitRel.Quotient G P) : ¬ rigid (index q) := by
    induction q using Quotient.inductionOn with
    | _ p => exact nonrigid p
  let copies := Equiv.sigmaCongrRight
    (fun q : MulAction.orbitRel.Quotient G P => (wholeCopies d rigid (index q) (clean q)).symm)
  exact (Equiv.sigmaEquivProd _ _).symm.trans (copies.trans
    (Peripherals.peripheralLiftOrbits site moves B.frame B.frame_move _
      B.vertexMark (fun q => B.unique (vertexClasses a q))))


end

end WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.atIncidence_rigid_iff
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.replacement_exists
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.replacement_increases_vertex_weight
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.replacement_left_at_rigid
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.replacementPeripheralOrbits

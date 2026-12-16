import WellNestedWordProblem.AnnulusSplitting.CornerCandidates
import WellNestedWordProblem.AnnulusSplitting.CornerOrder
import WellNestedWordProblem.AnnulusSplitting.ShiftedCrossing

/-! Select an actual deck translate by applying the nearest-candidate
comparison to the finite set of eligible translated pole pairs. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusNearestTranslate {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {m : Marking ev}

local notation "D" => liftedGraph v (1 : G)
local notation "X" => Boundary (Geometry.wordDistance m) (1 : G)

/-- Two distinct translated pole pairs of the same period are disjoint. -/
theorem AxisPoles.disjoint_translatedBy_of_ne {a : G} (P : AxisPoles m a)
    (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ) (g h : G)
    (different : (P.translatedBy δ hyp g).points ≠ (P.translatedBy δ hyp h).points) :
    Disjoint (P.translatedBy δ hyp g).points (P.translatedBy δ hyp h).points := by
  let α := boundaryAction m δ hyp
  let k := g⁻¹ * h
  have compose : α g '' (α k '' P.points) = α h '' P.points := by
    rw [Set.image_image]
    have action : ((α g : X → X) ∘ (α k : X → X)) = (α h : X → X) := by
      funext x
      change α g (α (g⁻¹ * h) x) = α h x
      rw [← Homeomorph.mul_apply, ← map_mul, ← mul_assoc, mul_inv_cancel, one_mul]
    change ((α g : X → X) ∘ (α k : X → X)) '' P.points = α h '' P.points
    rw [action]
  rw [P.translatedBy_points, P.translatedBy_points] at different ⊢
  rcases pole_pair_orbits m δ hyp (metricGroup_injective_zpowers P.live)
    P.along_metric P.against_metric k with same | apart
  · exact (different (by rw [← compose, same])).elim
  · rw [← compose]
    exact disjoint_image_of_injective (α g).injective apart.symm

set_option maxHeartbeats 900000 in
/-- A nonempty family of eligible translates with a signed pole in each
of two opposite corners has a nearest representative. The conclusion
recovers the transported track and ideal sides of that representative. -/
theorem exists_nearest_translated_axis_in_ideal_corner {a b c : G}
    (A : LocallyShortestAxis v a) (B : LocallyShortestAxis v b) (C : LocallyShortestAxis v c)
    (P : AxisPoles m a) (Q : AxisPoles m b) (R : AxisPoles m c)
    [SimplyConnectedSpace (Presentation.RegularCover v)] (ambient : (D).Preconnected)
    (oneEnd : Subsingleton (D).end) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ)
    (apartAB : Disjoint P.points Q.points) (meet : (A.trace ∩ B.trace).Nonempty)
    (i j : Bool) {p q : X} (poleP : p ∈ P.points) (pB : p ∈ B.idealSide m j)
    (poleQ : q ∈ Q.points) (qA : q ∈ A.idealSide m i)
    (eligible : Set G) (nonempty : eligible.Nonempty) (endpointSign : G → Bool)
    (chosen : ∀ g ∈ eligible, (R.translatedBy δ hyp g).endpoint (endpointSign g) ∈
      A.idealSide m i ∩ B.idealSide m j)
    (other : ∀ g ∈ eligible, (R.translatedBy δ hyp g).endpoint (!(endpointSign g)) ∈
      A.idealSide m (!i) ∩ B.idealSide m (!j))
    (apartA : ∀ g ∈ eligible, Disjoint P.points (R.translatedBy δ hyp g).points)
    (apartB : ∀ g ∈ eligible, Disjoint Q.points (R.translatedBy δ hyp g).points) :
    ∃ g ∈ eligible, ∃ (C' : LocallyShortestAxis v (MulAut.conj g c)) (s : Bool),
      C'.trace = v.mapTotalSheet (translateIdentity g⁻¹) ⁻¹' C.trace ∧
      (∀ t : Bool, boundaryAction m δ hyp g '' C.idealSide m t = C'.idealSide m t) ∧
      let W := (A.idealSide m i ∩ B.idealSide m j) ∩ C'.idealSide m s
      p ∈ W ∧ (R.translatedBy δ hyp g).endpoint (endpointSign g) ∈ W ∧ q ∉ W ∧
        ∀ h ∈ eligible, (R.translatedBy δ hyp h).points ≠ (R.translatedBy δ hyp g).points →
          Disjoint (R.translatedBy δ hyp h).points W := by
  classical
  let polesOf (g : G) := R.translatedBy δ hyp g
  let pairs := (fun g => (polesOf g).points) '' eligible
  have trivAB := P.trivial_common_period_of_disjoint Q δ hyp apartAB
  have compact := compact_disjoint_opposite_ideal_corners v m A B P Q ambient dim δ hyp trivAB i j
  have finite : pairs.Finite := by
    apply (finitely_many_pole_pairs m δ hyp (metricGroup_injective_zpowers R.live)
      R.along_metric R.against_metric compact.1 compact.2.1 compact.2.2).subset
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨⟨g, R.translatedBy_points δ hyp g⟩,
      ⟨_, (polesOf g).endpoint_mem_points _, chosen g hg⟩,
      ⟨_, (polesOf g).endpoint_mem_points _, other g hg⟩⟩
  let _ : Finite pairs := finite.to_subtype
  let _ : Nonempty pairs := (nonempty.image _).to_subtype
  have representative (d : pairs) : ∃ g ∈ eligible, (polesOf g).points = d.val := d.property
  choose move inFamily pairEq using representative
  let period (d : pairs) := MulAut.conj (move d) c
  let poles (d : pairs) : AxisPoles m (period d) := polesOf (move d)
  have realize (d : pairs) := C.exists_deck_translate δ hyp dim (move d)
  choose axes trace sides using realize
  have trivialA (d : pairs) := P.trivial_common_period_of_disjoint (poles d) δ hyp (apartA _ (inFamily d))
  have trivialB (d : pairs) := Q.trivial_common_period_of_disjoint (poles d) δ hyp (apartB _ (inFamily d))
  have trivialPair (d e : pairs) (different : d ≠ e) :=
    (poles d).trivial_common_period_of_disjoint (poles e) δ hyp
      (R.disjoint_translatedBy_of_ne δ hyp (move d) (move e)
        (fun eq => different (Subtype.ext ((pairEq d).symm.trans (eq.trans (pairEq e))))))
  obtain ⟨d, s, hp, selected, hq, exclude⟩ := exists_nearest_candidate_endpoint_in_ideal_corner
    A B P Q ambient oneEnd dim δ hyp trivAB meet i j poleP pB poleQ qA
    (I := pairs) axes poles trivialA trivialB trivialPair (fun d => endpointSign (move d))
    (fun d => chosen _ (inFamily d)) (fun d => other _ (inFamily d))
  refine ⟨move d, inFamily d, axes d, s, trace d, sides d, hp, selected, hq, ?_⟩
  intro h hh different
  let e : pairs := ⟨(polesOf h).points, ⟨h, hh, rfl⟩⟩
  have distinct : e ≠ d := fun equal => different
    ((congrArg Subtype.val equal).trans (pairEq d).symm)
  have disjoint := exclude e distinct
  change Disjoint (polesOf (move e)).points _ at disjoint
  rw [pairEq e] at disjoint
  exact disjoint

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.AxisPoles.disjoint_translatedBy_of_ne
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.exists_nearest_translated_axis_in_ideal_corner

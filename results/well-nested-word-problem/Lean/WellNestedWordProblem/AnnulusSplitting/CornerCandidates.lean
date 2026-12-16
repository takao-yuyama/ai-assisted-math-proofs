import WellNestedWordProblem.AnnulusSplitting.AxisSides
import WellNestedWordProblem.AnnulusSplitting.GeodesicDeck
import WNGeometryPolePairFiniteness

/-! Opposite ideal corners are disjoint compact sets. Only finitely
many translates of a periodic trace have poles meeting both. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusCornerCandidates {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} (v : Voltage K G) (m : Marking ev)
variable {a b c : G}

local notation "Cover" => CosetCover v (1 : G)
local notation "BoundaryAtOne" => Boundary (Geometry.wordDistance m) (1 : G)

/-- The ideal corners with both signs reversed are disjoint and compact. -/
theorem compact_disjoint_opposite_ideal_corners (A : LocallyShortestAxis v a) (B : LocallyShortestAxis v b)
    (P : AxisPoles m a) (Q : AxisPoles m b) (ambient : (liftedGraph v (1 : G)).Preconnected)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ)
    (trivial : ∀ i j : ℤ, a ^ i = b ^ j → a ^ i = 1) (i j : Bool) :
    let L := A.idealSide m i ∩ B.idealSide m j
    let R := A.idealSide m (!i) ∩ B.idealSide m (!j)
    IsCompact L ∧ IsCompact R ∧ Disjoint L R := by
  let _ : CompactSpace BoundaryAtOne := compact_boundary m δ hyp
  have sideA := A.idealSide_properties P ambient dim δ hyp
  have sideB := B.idealSide_properties Q ambient dim δ hyp
  refine ⟨((sideA i).1.inter (sideB j).1).isCompact, ((sideA (!i)).1.inter (sideB (!j)).1).isCompact, ?_⟩
  apply Set.disjoint_left.mpr
  intro z hz hw
  exact Set.disjoint_left.mp (P.disjoint_of_trivial_common_period Q δ hyp trivial)
    ((sideA i).2.2 ▸ (show z ∈ A.idealSide m i ∩ A.idealSide m (!i) from ⟨hz.1, hw.1⟩))
    ((sideB j).2.2 ▸ (show z ∈ B.idealSide m j ∩ B.idealSide m (!j) from ⟨hz.2, hw.2⟩))

/-- Deck multiplication acts by composition on the regular total space. -/
theorem mapTotalSheet_deck_mul (g h : G) :
    v.mapTotalSheet (translateIdentity (g * h)) =
      v.mapTotalSheet (translateIdentity g) ∘ v.mapTotalSheet (translateIdentity h) := by
  funext z
  obtain ⟨q, s⟩ := z
  induction s using Quotient.inductionOn with
  | _ x =>
    change (⟨q, Geometry.Schreier.vertex 1 ((g * h) * x)⟩ : Cover) = ⟨q, Geometry.Schreier.vertex 1 (g * (h * x))⟩
    rw [mul_assoc]

/-- A lift of a positioned cut is invariant under every deck power of
the period of its cyclic cover. -/
theorem cutGeodesicTrace_lift_period_preimage {S : Set (V × Geometry.Schreier.Vertex c)}
    (p : CutEdge v c S → EdgePosition) (k : ℤ) :
    let Z := cutGeodesicTrace v 1 (p ∘ projectRegularCutEdge v c)
    v.mapTotalSheet (translateIdentity (c ^ k)) ⁻¹' Z = Z := by
  have comp : v.mapTotalSheet (identityCosetToCoset c) ∘ v.mapTotalSheet (translateIdentity (c ^ k)) =
      v.mapTotalSheet (identityCosetToCoset c) := by
    funext z
    exact congrArg (fun s => (⟨z.1, s⟩ : CosetCover v c)) (identityCosetToCoset_translate_zpow c k z.2)
  simp only [← cutGeodesicTrace_preimage_identity v c p, preimage_preimage]
  change (v.mapTotalSheet (identityCosetToCoset c) ∘ v.mapTotalSheet (translateIdentity (c ^ k))) ⁻¹'
    cutGeodesicTrace v c p = v.mapTotalSheet (identityCosetToCoset c) ⁻¹' cutGeodesicTrace v c p
  rw [comp]

/-- For a fixed cyclically positioned trace, only finitely many actual
deck translates have poles meeting two opposite ideal corners. -/
theorem finitely_many_translated_regular_traces_in_opposite_ideal_corners
    (A : LocallyShortestAxis v a) (B : LocallyShortestAxis v b)
    (P : AxisPoles m a) (Q : AxisPoles m b) (R : AxisPoles m c)
    (ambient : (liftedGraph v (1 : G)).Preconnected) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ)
    (trivial : ∀ i j : ℤ, a ^ i = b ^ j → a ^ i = 1)
    {S : Set (V × Geometry.Schreier.Vertex c)} (p : CutEdge v c S → EdgePosition) (i j : Bool) :
    let Z := cutGeodesicTrace v 1 (p ∘ projectRegularCutEdge v c)
    let L := A.idealSide m i ∩ B.idealSide m j
    let U := A.idealSide m (!i) ∩ B.idealSide m (!j)
    let α := boundaryAction m δ hyp
    {W : Set Cover | ∃ g : G, W = v.mapTotalSheet (translateIdentity g⁻¹) ⁻¹' Z ∧
      ((α g '' R.points) ∩ L).Nonempty ∧ ((α g '' R.points) ∩ U).Nonempty}.Finite := by
  obtain ⟨left, right, apart⟩ :=
    compact_disjoint_opposite_ideal_corners v m A B P Q ambient dim δ hyp trivial i j
  let Z := cutGeodesicTrace v 1 (p ∘ projectRegularCutEdge v c)
  let moved (g : G) : Set Cover := v.mapTotalSheet (translateIdentity g⁻¹) ⁻¹' Z
  have stable (g : G) (k : ℤ) : moved (g * c ^ k) = moved g := by
    change v.mapTotalSheet (translateIdentity (g * c ^ k)⁻¹) ⁻¹' Z =
      v.mapTotalSheet (translateIdentity g⁻¹) ⁻¹' Z
    rw [mul_inv_rev, mapTotalSheet_deck_mul, ← zpow_neg]
    change v.mapTotalSheet (translateIdentity g⁻¹) ⁻¹'
      (v.mapTotalSheet (translateIdentity (c ^ (-k))) ⁻¹' Z) = v.mapTotalSheet (translateIdentity g⁻¹) ⁻¹' Z
    have invariant : v.mapTotalSheet (translateIdentity (c ^ (-k))) ⁻¹' Z = Z :=
      cutGeodesicTrace_lift_period_preimage v p (-k)
    rw [invariant]
  have agree : Geometry.Electric.Combing.toGroup G = (inferInstance : Group G) := Group.ext rfl
  have transferred : (letI := Geometry.Electric.Combing.toGroup G; ∀ (g : G) (k : ℤ), moved (g * c ^ k) = moved g) :=
    (congrArg (fun inst : Group G => letI := inst; ∀ (g : G) (k : ℤ), moved (g * c ^ k) = moved g) agree).mpr stable
  exact finitely_many_periodic_translates_between m δ hyp (metricGroup_injective_zpowers R.live)
    R.along_metric R.against_metric left right apart moved transferred

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.finitely_many_translated_regular_traces_in_opposite_ideal_corners

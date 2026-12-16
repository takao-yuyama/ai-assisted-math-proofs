import WellNestedWordProblem.AnnulusSplitting.GeometricSideOrbit

/-! The colours of the two geometric sides are preserved by pulling
back a positioned regular cut by a deck map. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusDeckSidePullback {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G}
variable {S : Set (V × Geometry.Schreier.Vertex (1 : G))}

local notation "Cover" => CosetCover v (1 : G)

/-- Each open side is transported by the deck map together with its
crossing parameters. The proof transports a path to a vertex of the
same colour. -/
theorem cutGeodesicSide_deckPullback
    (p : CutEdge v 1 S → EdgePosition) (g : G)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (i : Bool) :
    let E : CutEdge v 1 (translateVertex g ⁻¹' S) ≃ CutEdge v 1 S :=
      sheetCutEdgeEquiv v 1 (identityDeckSheet g) (identityDeckSheet_action g)
    v.mapTotalSheet (translateIdentity g) ⁻¹' cutGeodesicSide v 1 p i =
      cutGeodesicSide v 1 (p ∘ E) i := by
  let E := sheetCutEdgeEquiv v 1 (identityDeckSheet g) (identityDeckSheet_action g) (S := S)
  let q := p ∘ E
  let move := v.mapTotalSheet (translateIdentity g)
  let P := cutGeodesicTrace v 1 p
  let Q := cutGeodesicTrace v 1 q
  have trace : move ⁻¹' P = Q :=
    cutGeodesicTrace_sheetPullback v 1 (identityDeckSheet g) (identityDeckSheet_action g) p
  have disjoint (j : Bool) : Disjoint (cutGeodesicSide v 1 p j) (cutGeodesicSide v 1 p (!j)) := by
    cases j
    · exact (disjoint_cutGeodesicSides v 1 p).symm
    · exact disjoint_cutGeodesicSides v 1 p
  have goes (j : Bool) : cutGeodesicSide v 1 q j ⊆ move ⁻¹' cutGeodesicSide v 1 p j := by
    intro z hz
    obtain ⟨x, hx, path, onSide⟩ := exists_joinedIn_cutGeodesicSide_vertex v 1 q j hz
    let arc := path.map (continuous_mapTotalSheet_deck (v := v) g)
    have outside : range arc ⊆ Pᶜ := by
      rintro _ ⟨t, rfl⟩ hit
      have before : path t ∈ Q := by
        rw [← trace]
        exact hit
      exact cutGeodesicSide_subset_compl v 1 q j (onSide t) before
    obtain ⟨k, inside⟩ := exists_cutGeodesicSide_of_preconnected v 1 p dim
      (isPreconnected_range arc.continuous) outside
    have before : move ((fiberAtVertex v 1 x.1 x.2).val) ∈ cutGeodesicSide v 1 p k :=
      inside ⟨1, arc.target⟩
    have colour : translateVertex g x ∈ cutVertexSide 1 S j := by
      change x ∈ cutVertexSide 1 (translateVertex g ⁻¹' S) j at hx
      cases j <;> exact hx
    have after : move ((fiberAtVertex v 1 x.1 x.2).val) ∈ cutGeodesicSide v 1 p j :=
      (vertex_mem_cutGeodesicSide_iff v 1 p j (translateVertex g x)).mpr colour
    have same : k = j := by
      by_contra ne
      have opposite : k = !j := by cases k <;> cases j <;> simp_all
      exact Set.disjoint_left.mp (disjoint j) after (opposite ▸ before)
    have atStart : move z ∈ cutGeodesicSide v 1 p k := inside ⟨0, arc.source⟩
    exact same ▸ atStart
  change move ⁻¹' cutGeodesicSide v 1 p i = cutGeodesicSide v 1 q i
  refine Subset.antisymm (fun z hz => ?_) (goes i)
  by_contra miss
  have off : z ∈ (cutGeodesicSide v 1 q i)ᶜ := miss
  rw [compl_cutGeodesicSide_eq_trace_union q dim i] at off
  rcases off with onTrace | opposite
  · change z ∈ Q at onTrace
    rw [← trace] at onTrace
    exact cutGeodesicSide_subset_compl v 1 p i hz onTrace
  · exact Set.disjoint_left.mp (disjoint i) hz (goes (!i) opposite)

/-- Every member of the orbit of a positioned side is itself the side
given by the pulled back cut on the regular cover. -/
theorem LocallyShortestAxis.geometricSideOrbit_eq_geodesicSide {a : G}
    (A : LocallyShortestAxis v a) (g : G) (i : Bool) (n : ℤ)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) :
    let h := (g ^ n)⁻¹
    let E : CutEdge v 1 (translateVertex h ⁻¹' regularCutSide v a A.shore) ≃
        RegularCutEdge v a A.shore :=
      sheetCutEdgeEquiv v 1 (identityDeckSheet h) (identityDeckSheet_action h)
    A.geometricSideOrbit g i n = cutGeodesicSide v 1 (A.positions ∘ E) i :=
  cutGeodesicSide_deckPullback A.positions (g ^ n)⁻¹ dim i

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

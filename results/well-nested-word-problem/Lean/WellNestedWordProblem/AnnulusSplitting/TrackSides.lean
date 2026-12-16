import WellNestedWordProblem.AnnulusSplitting.GeometricLift
import WellNestedWordProblem.AnnulusSplitting.LiftedSides

/-! The oriented side recovered from a midpoint component realizes the
same geometric track as that component. Thus intersection with another
cut can be tested on the common crossed edges. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set SimpleGraph WNExternal.OpenAI.Polyhedron WellNestedWordProblem.GraphEnds WellNestedWordProblem.AnnulusSplitting.Presentation
open scoped BigOperators

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology deckAction
local instance instDiscreteTopologyVertex_wNAnnulusTrackSides {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} (v : Voltage K G) (a : G)

private theorem height_eq_of_active_common_edge {S U : Set (V × Geometry.Schreier.Vertex a)}
    (included : crossingEdges (liftedGraph v a) U ⊆ crossingEdges (liftedGraph v a) S)
    {p : CosetCover v a} {e : CutEdge v a U} (he : activeEdge v a U p e) :
    height v a S p = height v a U p := by
  classical
  have agrees (i : V) (active : 0 < p.1.val i) : vertexAt v a p i ∈ S ↔ vertexAt v a p i ∈ U := by
    let x := vertexAt v a p i
    have hx : activeVertex v a p x := activeVertex_at v a active
    have hx_left (member : x ∈ U) : x ∈ S := by
      have ne : x.1 ≠ e.val.2.1 :=
        fun same => e.property.2.2 (activeVertex_injective v a hx he.2 same ▸ member)
      have crossed : (x,e.val.2) ∈ crossingEdges (liftedGraph v a) U :=
        ⟨activeVertex_adj v a hx he.2 ne,member,e.property.2.2⟩
      exact (included crossed).2.1
    have hx_right (member : x ∉ U) : x ∉ S := by
      have ne : e.val.1.1 ≠ x.1 :=
        fun same => member (activeVertex_injective v a he.1 hx same ▸ e.property.2.1)
      have crossed : (e.val.1,x) ∈ crossingEdges (liftedGraph v a) U :=
        ⟨activeVertex_adj v a he.1 hx ne,e.property.2.1,member⟩
      exact (included crossed).2.2
    exact ⟨fun m => by_contra (fun h => hx_right h m),hx_left⟩
  simp only [height,Voltage.affineExtension]
  apply Finset.sum_congr rfl
  intro i _
  change p.1.val i * (cutValue S (vertexAt v a p i) : ℝ) =
    p.1.val i * (cutValue U (vertexAt v a p i) : ℝ)
  by_cases pos : 0 < p.1.val i
  · by_cases hit : vertexAt v a p i ∈ U
    · simp [cutValue,hit,(agrees i pos).mpr hit]
    · simp [cutValue,hit,mt (agrees i pos).mp hit]
  · rw [le_antisymm (le_of_not_gt pos) (p.1.property.1 i),zero_mul,zero_mul]

/-- Recolouring by the component's own oriented cut produces exactly
the chosen geometric track. -/
theorem track_eq_halfLevel_of_component_crossingEdges {S U : Set (V × Geometry.Schreier.Vertex a)}
    (C : (midpointGraph v a S).ConnectedComponent)
    (edges : crossingEdges (liftedGraph v a) U = componentCrossingEdges C) :
    track v a C = halfLevel v a U := by
  have included : crossingEdges (liftedGraph v a) U ⊆ crossingEdges (liftedGraph v a) S :=
    fun _ hp => componentCrossingEdges_subset C (edges ▸ hp)
  ext p
  constructor
  · rintro ⟨level,e,he,active⟩
    have crossing : e.val ∈ crossingEdges (liftedGraph v a) U := by rw [edges]; exact ⟨e,he,rfl⟩
    let f : CutEdge v a U := ⟨e.val,crossing⟩
    have act : activeEdge v a U p f := active
    exact (height_eq_of_active_common_edge v a included act).symm.trans level
  · intro level
    obtain ⟨f,active⟩ := exists_activeEdge v a U level
    have member : f.val ∈ componentCrossingEdges C := edges ▸ f.property
    obtain ⟨e,he,eq⟩ := member
    have act : activeEdge v a S p e :=
      ⟨congrArg Prod.fst eq ▸ active.1,congrArg Prod.snd eq ▸ active.2⟩
    exact ⟨(height_eq_of_active_common_edge v a included active).trans level,e,he,act⟩

theorem regularTrack_eq_preimage_halfLevel_of_component_crossingEdges
    {S : Set (V × Geometry.Schreier.Vertex a)} {C : (regularMidpointGraph v a S).ConnectedComponent}
    {U : Set (V × Geometry.Schreier.Vertex (1 : G))}
    (edges : crossingEdges (liftedGraph v 1) U = componentCrossingEdges C) :
    regularTrack v a C = regularToCoset v 1 ⁻¹' halfLevel v 1 U := by
  unfold regularTrack
  rw [track_eq_halfLevel_of_component_crossingEdges v 1 C edges]

/-- Disjoint geometric tracks in the midpoint realization give nested
vertex cuts. Connectedness of the second cut's two sides suffices. -/
theorem compatible_of_disjoint_halfLevels {S U T : Set (V × Geometry.Schreier.Vertex a)}
    (C : (midpointGraph v a S).ConnectedComponent)
    (edges : crossingEdges (liftedGraph v a) U = componentCrossingEdges C)
    (inside : ((liftedGraph v a).induce T).Preconnected)
    (outside : ((liftedGraph v a).induce Tᶜ).Preconnected)
    (apart : Disjoint (track v a C) (halfLevel v a T)) :
    Disjoint U T ∨ U ⊆ T ∨ T ⊆ U ∨ U ∪ T = univ := by
  rw [track_eq_halfLevel_of_component_crossingEdges v a C edges] at apart
  refine compatible_of_uncrossed_component_boundary C edges inside outside ?_
  intro x y cross
  by_contra wrong
  let t : unitInterval := ⟨1/2,by norm_num,by norm_num⟩
  have first : liftedEdgePoint v a cross.1 t ∈ halfLevel v a U :=
    (liftedEdgePoint_half_iff v a (S := U) cross.1 t).mpr ⟨fun eq => cross.2.2 (eq.mp cross.2.1),rfl⟩
  have second : liftedEdgePoint v a cross.1 t ∈ halfLevel v a T :=
    (liftedEdgePoint_half_iff v a (S := T) cross.1 t).mpr ⟨wrong,rfl⟩
  exact Set.disjoint_left.mp apart first second

omit [Fintype V] [DecidableEq V] in
private theorem translateVertex_cancel (g : G) (x : V × Geometry.Schreier.Vertex (1 : G)) :
    translateVertex g (translateVertex g⁻¹ x) = x := by
  rw [← translateVertex_mul,mul_inv_cancel,translateVertex_one]

omit [Fintype V] in
private theorem preconnected_induce_preimage_translateVertex (g : G) (U : Set (V × Geometry.Schreier.Vertex (1 : G)))
    (connected : ((liftedGraph v 1).induce U).Preconnected) :
    ((liftedGraph v 1).induce (translateVertex g ⁻¹' U)).Preconnected := by
  let A := translateVertex g ⁻¹' U
  let inv : (liftedGraph v 1).induce U →g (liftedGraph v 1).induce A :=
    { toFun := fun x => ⟨translateVertex g⁻¹ x.val,
        show translateVertex g (translateVertex g⁻¹ x.val) ∈ U from
          (translateVertex_cancel g x.val).symm ▸ x.property⟩
      map_rel' := fun adj => translateVertex_adj g⁻¹ adj }
  have onto (x : A) : inv ⟨translateVertex g x.val,x.property⟩ = x := by
    apply Subtype.ext
    change translateVertex g⁻¹ (translateVertex g x.val) = x.val
    simpa only [inv_inv] using translateVertex_cancel g⁻¹ x.val
  intro x y
  have path := (connected ⟨translateVertex g x.val,x.property⟩ ⟨translateVertex g y.val,y.property⟩).map inv
  rwa [onto x,onto y] at path

/-- Disjointness of a lifted track and its deck translate implies the
compatibility of the associated cuts in the universal cover. -/
theorem compatible_of_disjoint_regular_track_translate {S : Set (V × Geometry.Schreier.Vertex a)}
    {C : (regularMidpointGraph v a S).ConnectedComponent} {U : Set (V × Geometry.Schreier.Vertex (1 : G))}
    (edges : crossingEdges (liftedGraph v 1) U = componentCrossingEdges C)
    (inside : ((liftedGraph v 1).induce U).Preconnected)
    (outside : ((liftedGraph v 1).induce Uᶜ).Preconnected) (g : G)
    (apart : Disjoint (regularTrack v a C) ((fun p : RegularCover v => g • p) ⁻¹' regularTrack v a C)) :
    let A := translateVertex g ⁻¹' U
    Disjoint U A ∨ U ⊆ A ∨ A ⊆ U ∨ U ∪ A = univ := by
  let A := translateVertex g ⁻¹' U
  have apart' : Disjoint (track v 1 C) (halfLevel v 1 A) := by
    apply Set.disjoint_left.mpr
    intro z left right
    obtain ⟨p,hp⟩ := (regularHomeomorphIdentityCoset v).surjective z
    change regularToCoset v 1 p = z at hp
    have first : p ∈ regularTrack v a C := show regularToCoset v 1 p ∈ track v 1 C from hp.symm ▸ left
    have second : g • p ∈ regularTrack v a C := by
      rw [regularTrack_eq_preimage_halfLevel_of_component_crossingEdges v a edges]
      change height v 1 U (regularToCoset v 1 (g • p)) = 1/2
      rw [height_deck_preimage v, hp]
      exact right
    exact Set.disjoint_left.mp apart first second
  exact compatible_of_disjoint_halfLevels v 1 C edges
    (preconnected_induce_preimage_translateVertex v g U inside)
    (preconnected_induce_preimage_translateVertex v g Uᶜ outside) apart'

/-- If the translate has the same geometric track, the cut is preserved
or its two sides are interchanged. -/
theorem translateVertex_eq_or_compl_of_equal_regular_tracks {S : Set (V × Geometry.Schreier.Vertex a)}
    {C : (regularMidpointGraph v a S).ConnectedComponent} {U : Set (V × Geometry.Schreier.Vertex (1 : G))}
    (connected : (liftedGraph v 1).Preconnected)
    (edges : crossingEdges (liftedGraph v 1) U = componentCrossingEdges C) (g : G)
    (same : (fun p : RegularCover v => g • p) ⁻¹' regularTrack v a C = regularTrack v a C) :
    translateVertex g ⁻¹' U = U ∨ translateVertex g ⁻¹' U = Uᶜ := by
  let A := translateVertex g ⁻¹' U
  have levels : halfLevel v 1 A = halfLevel v 1 U := by
    ext z
    obtain ⟨p,hp⟩ := (regularHomeomorphIdentityCoset v).surjective z
    change regularToCoset v 1 p = z at hp
    rw [← hp]
    have hit := Set.ext_iff.mp same p
    rw [regularTrack_eq_preimage_halfLevel_of_component_crossingEdges v a edges] at hit
    change height v 1 U (regularToCoset v 1 (g • p)) = 1/2 ↔
      height v 1 U (regularToCoset v 1 p) = 1/2 at hit
    rw [height_deck_preimage v] at hit
    exact hit
  apply eq_or_compl_of_agreement_on_edges connected
  intro x y adj
  let t : unitInterval := ⟨1/2,by norm_num,by norm_num⟩
  have h := Set.ext_iff.mp levels (liftedEdgePoint v 1 adj t)
  rw [liftedEdgePoint_half_iff v 1 (S := A) adj t,liftedEdgePoint_half_iff v 1 (S := U) adj t] at h
  constructor
  · intro agree
    by_contra clash
    exact (h.mp ⟨clash,rfl⟩).1 agree
  · intro agree
    by_contra clash
    exact (h.mpr ⟨clash,rfl⟩).1 agree

end WellNestedWordProblem.AnnulusSplitting.Tracks

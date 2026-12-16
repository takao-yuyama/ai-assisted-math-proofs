import WellNestedWordProblem.AnnulusSplitting.LiftedTrack
import WellNestedWordProblem.AnnulusSplitting.TrackCollar

/-! Interpret the graph stabilizer as an actual stabilizer of the
lifted geometric track in the regular presentation cover. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set SimpleGraph WellNestedWordProblem.GraphEnds WNExternal.OpenAI.Polyhedron
open WNExternal.OpenAI.Polyhedron.Voltage (rightAct)
open WellNestedWordProblem.AnnulusSplitting.Presentation
open scoped BigOperators

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology deckAction
local instance instDiscreteTopologyVertex_wNAnnulusGeometricLift {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} (v : Voltage K G) (a : G)

private def identityToCyclicCover (p : CosetCover v (1 : G)) : CosetCover v a :=
  ⟨p.1,identityCosetToCoset a p.2⟩

private theorem identityToCyclicCover_regular (p : RegularCover v) :
    identityToCyclicCover v a (regularToCoset v 1 p) = regularToCoset v a p := by
  rcases p with ⟨x,⟨g⟩⟩
  rfl

private theorem sheetAt_identityToCyclicCover (p : CosetCover v (1 : G)) (i : V) :
    v.sheetAt (identityToCyclicCover v a p) i = identityCosetToCoset a (v.sheetAt p i) := by
  let j := (v.core (A := Geometry.Schreier.Vertex (1 : G))).indexAt p.1
  change rightAct (v.value j i) (identityCosetToCoset a p.2) =
    identityCosetToCoset a (rightAct (v.value j i) p.2)
  exact (identityCosetToCoset_equivariant a _ _).symm

private theorem height_identityToCyclicCover (S : Set (V × Geometry.Schreier.Vertex a)) (p : CosetCover v (1 : G)) :
    height v a S (identityToCyclicCover v a p) = height v 1 (regularCutSide v a S) p := by
  simp only [height,Voltage.affineExtension]
  apply Finset.sum_congr rfl
  intro i _
  rw [sheetAt_identityToCyclicCover]
  rfl

/-- The cyclic quotient pulls the half-level back to the half-level
of the induced coloring in the regular cover. -/
theorem regularToCoset_preimage_halfLevel (S : Set (V × Geometry.Schreier.Vertex a)) :
    regularToCoset v a ⁻¹' halfLevel v a S =
      regularToCoset v 1 ⁻¹' halfLevel v 1 (regularCutSide v a S) := by
  ext p
  change height v a S (regularToCoset v a p) = 1/2 ↔ height v 1 (regularCutSide v a S) (regularToCoset v 1 p) = 1/2
  rw [← identityToCyclicCover_regular v a p,height_identityToCyclicCover]

/-- The part of the lifted geometric half-level represented by a
component of the regular midpoint graph. -/
def regularTrack {S : Set (V × Geometry.Schreier.Vertex a)}
    (C : (regularMidpointGraph v a S).ConnectedComponent) : Set (RegularCover v) :=
  regularToCoset v 1 ⁻¹' track v 1 C

theorem isPathConnected_regularTrack {S : Set (V × Geometry.Schreier.Vertex a)}
    (C : (regularMidpointGraph v a S).ConnectedComponent) : IsPathConnected (regularTrack v a C) :=
  (regularHomeomorphIdentityCoset v).isPathConnected_preimage.mpr (isPathConnected_track v 1 C)

/-- The graph component is realized by a connected component of the
full inverse image of the essential half-level. -/
theorem connectedComponentIn_preimage_halfLevel_eq_regularTrack
    (dim : ∀ cell ∈ K.faces, cell.card ≤ 3) {S : Set (V × Geometry.Schreier.Vertex a)}
    {C : (regularMidpointGraph v a S).ConnectedComponent} {p : RegularCover v}
    (hp : p ∈ regularTrack v a C) :
    connectedComponentIn (regularToCoset v a ⁻¹' halfLevel v a S) p = regularTrack v a C := by
  let H := regularHomeomorphIdentityCoset v
  let U := regularToCoset v a ⁻¹' halfLevel v a S
  have hpU : p ∈ U := by
    change p ∈ regularToCoset v a ⁻¹' halfLevel v a S
    rw [regularToCoset_preimage_halfLevel]
    exact hp.1
  have onto : H '' U = halfLevel v 1 (regularCutSide v a S) := by
    change H '' (regularToCoset v a ⁻¹' halfLevel v a S) = _
    rw [regularToCoset_preimage_halfLevel]
    exact image_preimage_eq _ H.surjective
  have component : connectedComponentIn (halfLevel v 1 (regularCutSide v a S)) (H p) = track v 1 C :=
    connectedComponentIn_eq_track v 1 dim hp
  refine Subset.antisymm (fun y hy => ?_) ?_
  · have mapped := H.continuous.continuousOn.mapsTo_connectedComponentIn hpU hy
    rw [onto,component] at mapped
    exact mapped
  · exact (isPathConnected_regularTrack v a C).isConnected.2.subset_connectedComponentIn hp
      (fun x hx => (regularToCoset_preimage_halfLevel v a S).symm ▸ hx.1)

private def translateIdentityCover (g : G) (p : CosetCover v (1 : G)) : CosetCover v (1 : G) :=
  ⟨p.1,translateIdentity g p.2⟩

private theorem sheetAt_translateIdentityCover (g : G) (p : CosetCover v (1 : G)) (i : V) :
    v.sheetAt (translateIdentityCover v g p) i = translateIdentity g (v.sheetAt p i) := by
  let j := (v.core (A := Geometry.Schreier.Vertex (1 : G))).indexAt p.1
  change rightAct (v.value j i) (translateIdentity g p.2) =
    translateIdentity g (rightAct (v.value j i) p.2)
  exact (translateIdentity_rightAct g _ _).symm

private theorem height_translateIdentityCover (S : Set (V × Geometry.Schreier.Vertex a)) (k : ℤ)
    (p : CosetCover v (1 : G)) :
    height v 1 (regularCutSide v a S) (translateIdentityCover v (a ^ k) p) =
      height v 1 (regularCutSide v a S) p := by
  simp only [height,Voltage.affineExtension]
  apply Finset.sum_congr rfl
  intro i _
  rw [sheetAt_translateIdentityCover]
  change p.1.val i * (cutValue (regularCutSide v a S) (translateVertex (a ^ k) (i,v.sheetAt p i)) : ℝ) =
    p.1.val i * (cutValue (regularCutSide v a S) (i,v.sheetAt p i) : ℝ)
  have same : translateVertex (a ^ k) (i,v.sheetAt p i) ∈ regularCutSide v a S ↔
      (i,v.sheetAt p i) ∈ regularCutSide v a S := by
    change identityGraphToCoset v a (translateVertex (a ^ k) (i,v.sheetAt p i)) ∈ S ↔
      identityGraphToCoset v a (i,v.sheetAt p i) ∈ S
    rw [project_translate]
  by_cases h : (i,v.sheetAt p i) ∈ regularCutSide v a S
  · simp [cutValue,h,same.mpr h]
  · simp [cutValue,h,mt same.mp h]

private theorem translateIdentityCover_mapsTo_track {S : Set (V × Geometry.Schreier.Vertex a)}
    (C : (regularMidpointGraph v a S).ConnectedComponent) (k : ℤ)
    (fixes : C.map (translateRegularMidpointGraph v a S k) = C) :
    Set.MapsTo (translateIdentityCover v (a ^ k)) (track v 1 C) (track v 1 C) := by
  intro p hp
  have level : translateIdentityCover v (a ^ k) p ∈ halfLevel v 1 (regularCutSide v a S) := by
    change height v 1 (regularCutSide v a S) _ = _
    rw [height_translateIdentityCover]
    exact hp.1
  obtain ⟨e,he,active⟩ := hp.2
  let f := translateRegularMidpointGraph v a S k
  have moved : f e ∈ C.supp := by
    rw [← fixes, ConnectedComponent.mem_supp_iff, ← ConnectedComponent.map_mk]
    rw [(C.mem_supp_iff e).mp he]
  refine ⟨level,f e,moved,⟨⟨active.1.1,?_⟩,⟨active.2.1,?_⟩⟩⟩
  · rw [sheetAt_translateIdentityCover]
    exact congrArg (translateIdentity (a ^ k)) active.1.2
  · rw [sheetAt_translateIdentityCover]
    exact congrArg (translateIdentity (a ^ k)) active.2.2

private theorem regularToCoset_deck_identity (g : G) (p : RegularCover v) :
    regularToCoset v 1 (g • p) = translateIdentityCover v g (regularToCoset v 1 p) := by
  rcases p with ⟨x,⟨s⟩⟩
  rfl

/-- Pulling back a cut along a deck translation pulls back its
geometric height function along the same translation. -/
theorem height_deck_preimage (U : Set (V × Geometry.Schreier.Vertex (1 : G))) (g : G) (p : RegularCover v) :
    height v 1 U (regularToCoset v 1 (g • p)) =
      height v 1 (translateVertex g ⁻¹' U) (regularToCoset v 1 p) := by
  rw [regularToCoset_deck_identity]
  simp only [height,Voltage.affineExtension]
  apply Finset.sum_congr rfl
  intro i _
  rw [sheetAt_translateIdentityCover]
  rfl

/-- The subgroup carried by the midpoint construction stabilizes the
geometric component under the actual presentation-cover deck action. -/
theorem image_regularTrack_of_mem_deckStabilizer {S : Set (V × Geometry.Schreier.Vertex a)}
    {C : (regularMidpointGraph v a S).ConnectedComponent} {g : G}
    (hg : g ∈ regularMidpointDeckStabilizer v a C) :
    (fun p : RegularCover v => g • p) '' regularTrack v a C = regularTrack v a C := by
  have sends {g : G} (member : g ∈ regularMidpointDeckStabilizer v a C) :
      Set.MapsTo (fun p : RegularCover v => g • p) (regularTrack v a C) (regularTrack v a C) := by
    obtain ⟨k,fixes,rfl⟩ := member
    intro p hp
    change regularToCoset v 1 ((a ^ k) • p) ∈ track v 1 C
    rw [regularToCoset_deck_identity]
    exact translateIdentityCover_mapsTo_track v a C k fixes hp
  apply Subset.antisymm
  · rintro x ⟨p,hp,hx⟩
    exact hx ▸ sends hg hp
  · intro p hp
    exact ⟨g⁻¹ • p,sends ((regularMidpointDeckStabilizer v a C).inv_mem hg) hp,smul_inv_smul g p⟩

/-- An element of the stabilizing cyclic subgroup is represented by a
loop in the projected track, witnessed by a path to its deck translate
in the regular track. -/
theorem exists_track_path_to_deck_translate {S : Set (V × Geometry.Schreier.Vertex a)}
    {C : (regularMidpointGraph v a S).ConnectedComponent} {g : G}
    (hg : g ∈ regularMidpointDeckStabilizer v a C) {p : RegularCover v}
    (hp : p ∈ regularTrack v a C) :
    ∃ γ : Path p (g • p), (∀ t, γ t ∈ regularTrack v a C) ∧
      regularToCoset v a (g • p) = regularToCoset v a p := by
  have image := image_regularTrack_of_mem_deckStabilizer v a hg
  have hit : g • p ∈ regularTrack v a C := image ▸ ⟨p,hp,rfl⟩
  obtain ⟨γ,in_track⟩ := (isPathConnected_regularTrack v a C).joinedIn p hp (g • p) hit
  refine ⟨γ,in_track,?_⟩
  obtain ⟨k,_,rfl⟩ := hg
  rw [← identityToCyclicCover_regular v a ((a ^ k) • p),regularToCoset_deck_identity,
    ← identityToCyclicCover_regular v a p]
  obtain ⟨i,_⟩ := exists_positive K p.1
  have sheet := congrArg (fun x : V × Geometry.Schreier.Vertex a => x.2)
    (project_translate (v := v) (a := a) k (i,(regularToCoset v 1 p).2))
  exact congrArg (fun s : Geometry.Schreier.Vertex a => (⟨p.1,s⟩ : CosetCover v a)) sheet

end WellNestedWordProblem.AnnulusSplitting.Tracks

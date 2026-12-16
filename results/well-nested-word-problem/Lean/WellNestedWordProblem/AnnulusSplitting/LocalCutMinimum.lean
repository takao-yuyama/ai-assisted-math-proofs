import WellNestedWordProblem.AnnulusSplitting.FinitePatchFaces
import WellNestedWordProblem.AnnulusSplitting.LiftedTrack
import WellNestedWordProblem.AnnulusSplitting.MinimizerCutLength

/-! A finite change to a lifted cut can be compared downstairs whenever
projection is injective on the changed vertices and their neighbours. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusLocalCutMinimum {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [DecidableEq V] [Group G] {K : AbstractSimplicialComplex V}
variable (v : Voltage K G) (a : G)
variable {F W : Set (V × Geometry.Schreier.Vertex (1 : G))} {S T : Set (V × Geometry.Schreier.Vertex a)}

local notation "π" => identityGraphToCoset v a
local notation "D₁" => liftedGraph v (1 : G)
local notation "Dₐ" => liftedGraph v a

private theorem exists_projected_positions
    (p : CutEdge v a S → EdgePosition) (q : CutEdge v 1 W → EdgePosition)
    (injective : Set.InjOn π (closedNeighborhood D₁ F))
    (colours : ∀ x ∈ closedNeighborhood D₁ F, x ∈ W ↔ π x ∈ T)
    (outside : ∀ x ∉ π '' F, x ∈ T ↔ x ∈ S) :
    ∃ r : CutEdge v a T → EdgePosition,
      (∀ (e : CutEdge v 1 W), e.val ∈ touchingEdges D₁ F → ∀ d : CutEdge v a T,
        (π e.val.1,π e.val.2) = d.val → q e = r d) ∧
      ∀ (d : CutEdge v a T), d.val ∉ touchingEdges Dₐ (π '' F) → ∀ e : CutEdge v a S,
        d.val = e.val → r d = p e := by
  classical
  have nearby (d : CutEdge v a T) (hd : d.val ∈ touchingEdges Dₐ (π '' F)) :
      ∃ e : CutEdge v 1 W, e.val ∈ touchingEdges D₁ F ∧ (π e.val.1,π e.val.2) = d.val := by
    have mem : d.val ∈ crossingEdges Dₐ T ∩ touchingEdges Dₐ (π '' F) := ⟨d.property,hd⟩
    rw [← image_localCrossingEdges π (fun adj => identityGraphToCoset_lift v a adj) colours] at mem
    obtain ⟨e,⟨cross,hit⟩,eq⟩ := mem
    exact ⟨⟨e,cross⟩,hit,eq⟩
  have far (d : CutEdge v a T) (hd : d.val ∉ touchingEdges Dₐ (π '' F)) :
      ∃ e : CutEdge v a S, d.val = e.val := by
    have left : d.val.1 ∉ π '' F := fun h => hd ⟨d.property.1,Or.inl h⟩
    have right : d.val.2 ∉ π '' F := fun h => hd ⟨d.property.1,Or.inr h⟩
    exact ⟨⟨d.val,d.property.1,(outside _ left).mp d.property.2.1,mt (outside _ right).mpr d.property.2.2⟩,rfl⟩
  let r (d : CutEdge v a T) := if hd : d.val ∈ touchingEdges Dₐ (π '' F) then
    q (nearby d hd).choose else p (far d hd).choose
  refine ⟨r,?_,?_⟩
  · intro e he d hit
    have hd : d.val ∈ touchingEdges Dₐ (π '' F) := hit ▸ touchingEdges_map π he
    have other := (nearby d hd).choose_spec
    have same := touchingEdges_injOn π injective he other.1 (hit.trans other.2.symm)
    unfold r
    rw [dite_eq_left hd]
    exact congrArg q (Subtype.ext same)
  · intro d hd e same
    unfold r
    rw [dite_eq_right hd]
    exact congrArg p (Subtype.ext ((far d hd).choose_spec.symm.trans same))

private theorem not_mem_image_of_near_outside (injective : Set.InjOn π (closedNeighborhood D₁ F))
    {x : V × Geometry.Schreier.Vertex (1 : G)} (near : x ∈ closedNeighborhood D₁ F) (outside : x ∉ F) :
    π x ∉ π '' F := by
  rintro ⟨y,hy,hit⟩
  exact outside (injective (mem_closedNeighborhood_of_mem hy) near hit ▸ hy)

private theorem regular_lift_cutFaceLength (p : CutEdge v a S → EdgePosition) (f : CoverCell v (1 : G) 3) :
    cutFaceLength v (1 : G) (regularCutSide v a S) (p ∘ projectRegularCutEdge v a) f =
      cutFaceLength v a S p (regularFaceProjection v a f) := by
  apply cutFaceLength_mapSheet v 1 (regularCutSide v a S)
    (identityCosetToCoset a) (identityCosetToCoset_equivariant a)
    (p ∘ projectRegularCutEdge v a) p f (fun _ => Iff.rfl)
  intro i j hi hj
  apply congrArg p
  exact Subtype.ext rfl

variable [Fintype V]

/-- The positioned cut minimizes crossing-edge weight and then length
against every replacement that agrees with it off a finite set of vertices. -/
def LocallyShortestRegularCut (U : Set (V × Geometry.Schreier.Vertex (1 : G)))
    (p : CutEdge v 1 U → EdgePosition) : Prop :=
  ∀ (F : Set (V × Geometry.Schreier.Vertex (1 : G))) (finite : F.Finite)
    (W : Set (V × Geometry.Schreier.Vertex (1 : G))) (q : CutEdge v 1 W → EdgePosition),
    (∀ x ∉ F, x ∈ U ↔ x ∈ W) →
    (∀ (e : CutEdge v 1 U) (d : CutEdge v 1 W),
      e.val = d.val → e.val ∉ touchingEdges D₁ F → p e = q d) →
    localCutWeight D₁ F U ≤ localCutWeight D₁ F W ∧
      (localCutWeight D₁ F U = localCutWeight D₁ F W →
        localCutLength v 1 finite p ≤ localCutLength v 1 finite q)

/-- For an edge-weight comparison only, any positions extending the
unchanged ones give a valid finite replacement. -/
theorem LocallyShortestRegularCut.weight_le {U : Set (V × Geometry.Schreier.Vertex (1 : G))}
    {p : CutEdge v 1 U → EdgePosition} (minimum : LocallyShortestRegularCut v U p)
    (finite : F.Finite) (outside : ∀ x ∉ F, x ∈ U ↔ x ∈ W) : localCutWeight D₁ F U ≤ localCutWeight D₁ F W := by
  classical
  let q (d : CutEdge v 1 W) : EdgePosition :=
    if was : d.val ∈ crossingEdges D₁ U then p ⟨d.val,was⟩ else ⟨1 / 2, by norm_num, by norm_num⟩
  have agrees (e : CutEdge v 1 U) (d : CutEdge v 1 W) (same : e.val = d.val)
      (_ : e.val ∉ touchingEdges D₁ F) : p e = q d := by
    have was : d.val ∈ crossingEdges D₁ U := same ▸ e.property
    unfold q
    rw [dite_eq_left was]
    exact congrArg p (Subtype.ext same)
  exact (minimum F finite W q outside agrees).1

/-- A shortest cut remains minimal against any replacement supported on
a finite set of lifted vertices that projects injectively with its
neighbours. At equal local weight it has least local hyperbolic length. -/
theorem ShortestCut.le_localReplacement (m : ShortestCut v a S) {F W : Set (V × Geometry.Schreier.Vertex (1 : G))}
    (finite : F.Finite) (injective : Set.InjOn π (closedNeighborhood D₁ F))
    (q : CutEdge v 1 W → EdgePosition)
    (outside : ∀ x ∉ F, x ∈ regularCutSide v a S ↔ x ∈ W)
    (positions : ∀ (e : RegularCutEdge v a S) (d : CutEdge v 1 W),
      e.val = d.val → e.val ∉ touchingEdges D₁ F → m.positions (projectRegularCutEdge v a e) = q d) :
    localCutWeight D₁ F (regularCutSide v a S) ≤ localCutWeight D₁ F W ∧
      (localCutWeight D₁ F (regularCutSide v a S) = localCutWeight D₁ F W →
        localCutLength v 1 finite (m.positions ∘ projectRegularCutEdge v a) ≤ localCutLength v 1 finite q) := by
  let D := projectedReplacement π F W S
  let _ := graphLocallyFinite v a
  have outsideD (x : V × Geometry.Schreier.Vertex a) (hx : x ∉ π '' F) : x ∈ D ↔ x ∈ S :=
    mem_projectedReplacement_outside π hx
  have cutD : FiniteCut Dₐ D := m.cut.congr_finiteDifference (projectedReplacement_finiteDifference π finite)
  have colours (x : V × Geometry.Schreier.Vertex (1 : G)) (hx : x ∈ closedNeighborhood D₁ F) :
      x ∈ W ↔ π x ∈ D :=
    (mem_projectedReplacement_of_near π injective (fun y hy => (outside y hy).symm) hx).symm
  obtain ⟨r,on,off⟩ := exists_projected_positions v a m.positions q injective colours outsideD
  have lift := fun {x y} (adj : (liftedGraph v a).Adj (π x) y) => identityGraphToCoset_lift v a adj
  have srcWeight : localCutWeight D₁ F (regularCutSide v a S) = localCutWeight Dₐ (π '' F) S :=
    localCutWeight_map π lift injective (fun _ _ => Iff.rfl)
  have dstWeight : localCutWeight D₁ F W = localCutWeight Dₐ (π '' F) D :=
    localCutWeight_map π lift injective colours
  have localWeight := localCutWeight_le_iff m.cut cutD (fun x hx => (outsideD x hx).symm)
  refine ⟨srcWeight.le.trans ((localWeight.mpr (m.weight D cutD)).trans dstWeight.ge),fun equal => ?_⟩
  have equivWeight : localCutWeight Dₐ (π '' F) S = localCutWeight Dₐ (π '' F) D :=
    srcWeight.symm.trans (equal.trans dstWeight)
  have sameWeight : (crossingEdges Dₐ D).ncard = (crossingEdges Dₐ S).ncard := le_antisymm
    ((localCutWeight_le_iff cutD m.cut outsideD).mp equivWeight.ge) (localWeight.mp equivWeight.le)
  have srcLength := localCutLength_map v a finite injective (m.positions ∘ projectRegularCutEdge v a)
    m.positions (fun f _ => regular_lift_cutFaceLength v a m.positions f)
  have dstLength : localCutLength v 1 finite q = localCutLength v a (finite.image π) r := by
    apply localCutLength_map v a finite injective q r
    intro f hf
    have near (i : f.base.val) : liftedCellVertex v 1 f i ∈ closedNeighborhood D₁ F :=
      vertex_mem_closedNeighborhood_of_touchingFace v 1 hf i
    have same (i : f.base.val) : liftedCellVertex v 1 f i ∈ W ↔
        liftedCellVertex v a (regularFaceProjection v a f) i ∈ D := colours _ (near i)
    apply cutFaceLength_mapSheet v 1 W (identityCosetToCoset a) (identityCosetToCoset_equivariant a) q r f same
    intro i j hi hj
    let e := faceCrossingEdge v 1 W hi hj
    let d := faceCrossingEdge v a D ((same i).mp hi) (mt (same j).mpr hj)
    change q e = r d
    by_cases he : e.val ∈ touchingEdges D₁ F
    · exact on e he d rfl
    · have left : liftedCellVertex v 1 f i ∉ F := fun h => he ⟨e.property.1,Or.inl h⟩
      have right : liftedCellVertex v 1 f j ∉ F := fun h => he ⟨e.property.1,Or.inr h⟩
      let orig := faceCrossingEdge v 1 (regularCutSide v a S)
        ((outside _ left).mpr hi) (mt (outside _ right).mp hj)
      have noD : d.val ∉ touchingEdges Dₐ (π '' F) := by
        rintro ⟨_,h | h⟩
        · exact not_mem_image_of_near_outside v a injective (near i) left h
        · exact not_mem_image_of_near_outside v a injective (near j) right h
      exact (positions orig e rfl he).symm.trans (off d noD (projectRegularCutEdge v a orig) rfl).symm
  have agree (f : CoverCell v a 3) (hf : f ∉ touchingFaces v a (π '' F)) :
      cutFaceLength v a S m.positions f = cutFaceLength v a D r f := by
    have absent (i : f.base.val) : liftedCellVertex v a f i ∉ π '' F :=
      fun h => hf (mem_touchingFaces_of_vertex v a i h)
    have same (i : f.base.val) : liftedCellVertex v a f i ∈ S ↔ liftedCellVertex v a f i ∈ D :=
      (outsideD _ (absent i)).symm
    apply cutFaceLength_congr_colors v a S m.positions r f same
    intro i j hi hj
    let e := faceCrossingEdge v a S hi hj
    let d := faceCrossingEdge v a D ((same i).mp hi) (mt (same j).mpr hj)
    have noD : d.val ∉ touchingEdges Dₐ (π '' F) := by
      rintro ⟨_,h | h⟩
      · exact absent i h
      · exact absent j h
    exact (off d noD e rfl).symm
  rw [srcLength,dstLength]
  exact (localCutLength_le_iff v a (finite.image π) m.cut cutD m.positions r agree).mpr
    (m.shortest D cutD r sameWeight)

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.ShortestCut.le_localReplacement

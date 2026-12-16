import WNGraphFiniteCutReplacement
import WellNestedWordProblem.AnnulusSplitting.CutTotalLength
import WellNestedWordProblem.AnnulusSplitting.CyclicPowerCover

/-! Triangles incident to a finite vertex set form a finite family.
Projection gives a bijection of these triangles when it is injective
on the vertex set and its neighbours. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set SimpleGraph WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open scoped BigOperators

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusFinitePatchFaces {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [DecidableEq V] [Group G] {K : AbstractSimplicialComplex V}
variable (v : Voltage K G) (a : G)

/-- The lifted triangles containing at least one of the specified vertices. -/
def touchingFaces (F : Set (V × Geometry.Schreier.Vertex a)) : Set (CoverCell v a 3) :=
  {f | ∃ x ∈ F, f.HasVertex x}

theorem mem_touchingFaces_of_vertex {F : Set (V × Geometry.Schreier.Vertex a)} {f : CoverCell v a 3}
    (i : f.base.val) (hi : liftedCellVertex v a f i ∈ F) : f ∈ touchingFaces v a F :=
  ⟨liftedCellVertex v a f i,hi,⟨i.property,rfl⟩⟩

theorem vertex_mem_closedNeighborhood_of_touchingFace {F : Set (V × Geometry.Schreier.Vertex a)} {f : CoverCell v a 3}
    (touch : f ∈ touchingFaces v a F) (i : f.base.val) :
    liftedCellVertex v a f i ∈ closedNeighborhood (liftedGraph v a) F := by
  obtain ⟨x,hx,atF⟩ := touch
  let j : f.base.val := ⟨x.1,atF.member⟩
  have hit : liftedCellVertex v a f j = x := Prod.ext rfl atF.sheet
  have hj : liftedCellVertex v a f j ∈ F := hit.symm ▸ hx
  by_cases same : j = i
  · exact mem_closedNeighborhood_of_mem (same ▸ hj)
  · exact mem_closedNeighborhood_of_adj hj (liftedCellVertex_adj v a same)

abbrev regularFaceProjection : CoverCell v (1 : G) 3 → CoverCell v a 3 :=
  LiftedCell.mapSheet (identityCosetToCoset a) (identityCosetToCoset_equivariant a)

theorem regularFaceProjection_map {F : Set (V × Geometry.Schreier.Vertex (1 : G))} {f : CoverCell v (1 : G) 3}
    (touch : f ∈ touchingFaces v 1 F) :
    regularFaceProjection v a f ∈ touchingFaces v a (identityGraphToCoset v a '' F) := by
  obtain ⟨x,hx,atF⟩ := touch
  let π := identityGraphToCoset v a
  exact ⟨π x,mem_image_of_mem _ hx,⟨atF.member,congrArg (identityCosetToCoset a) atF.sheet⟩⟩

theorem regularFaceProjection_lift {F : Set (V × Geometry.Schreier.Vertex (1 : G))} {f : CoverCell v a 3}
    (touch : f ∈ touchingFaces v a (identityGraphToCoset v a '' F)) :
    ∃ g ∈ touchingFaces v 1 F, regularFaceProjection v a g = f := by
  obtain ⟨y,⟨x,hx,hit⟩,atF⟩ := touch
  have first : x.1 = y.1 := congrArg Prod.fst hit
  have mem : x.1 ∈ f.base.val := first.symm ▸ atF.member
  let i : f.base.val := ⟨x.1,mem⟩
  let g := LiftedCell.atSheet v f.base i x.2
  have root : g.sheet i = x.2 := LiftedCell.atSheet_root v f.base i x.2
  refine ⟨g,⟨x,hx,⟨mem,root⟩⟩,LiftedCell.eq_of_base_and_sheet rfl mem mem ?_⟩
  have second := congrArg (fun z : V × Geometry.Schreier.Vertex a => z.2) hit
  change identityCosetToCoset a x.2 = y.2 at second
  have index : i = (⟨y.1,atF.member⟩ : f.base.val) := Subtype.ext first
  change identityCosetToCoset a (g.sheet i) = f.sheet i
  rw [root,second,index]
  exact atF.sheet.symm

theorem regularFaceProjection_injOn {F : Set (V × Geometry.Schreier.Vertex (1 : G))}
    (injective : Set.InjOn (identityGraphToCoset v a) (closedNeighborhood (liftedGraph v (1 : G)) F)) :
    Set.InjOn (regularFaceProjection v a) (touchingFaces v 1 F) := by
  intro f hf g hg equal
  obtain ⟨x,hx,atF⟩ := hf
  have base : f.base = g.base := congrArg (fun c : CoverCell v a 3 => c.base) equal
  have other : x.1 ∈ g.base.val := base ▸ atF.member
  let i : f.base.val := ⟨x.1,atF.member⟩
  let j : g.base.val := ⟨x.1,other⟩
  let π := identityGraphToCoset v a
  have projF : (regularFaceProjection v a f).HasVertex (π (liftedCellVertex v 1 f i)) := ⟨i.property,rfl⟩
  have projG : (regularFaceProjection v a g).HasVertex (π (liftedCellVertex v 1 g j)) := ⟨j.property,rfl⟩
  have projF' : (regularFaceProjection v a g).HasVertex (π (liftedCellVertex v 1 f i)) := equal ▸ projF
  have projected : π (liftedCellVertex v 1 f i) = π (liftedCellVertex v 1 g j) :=
    Prod.ext rfl (projF'.sheet.symm.trans projG.sheet)
  have vertices := injective (vertex_mem_closedNeighborhood_of_touchingFace v 1 ⟨x,hx,atF⟩ i)
    (vertex_mem_closedNeighborhood_of_touchingFace v 1 hg j) projected
  exact LiftedCell.eq_of_base_and_sheet base i.property j.property (congrArg Prod.snd vertices)

variable [Fintype V]

theorem touchingFaces_finite {F : Set (V × Geometry.Schreier.Vertex a)} (finite : F.Finite) :
    (touchingFaces v a F).Finite := by
  let facesAt (x : V × Geometry.Schreier.Vertex a) := {f : CoverCell v a 3 | f.HasVertex x}
  have finiteAt (x : V × Geometry.Schreier.Vertex a) : (facesAt x).Finite := by
    apply (Set.finite_univ : (univ : Set (Cell K 3)).Finite).of_injOn
      (f := fun f : CoverCell v a 3 => f.base) (mapsTo_univ _ _)
    intro f hf g hg equal
    exact LiftedCell.eq_of_base_and_sheet equal hf.member hg.member (hf.sheet.trans hg.sheet.symm)
  apply (finite.biUnion fun x _ => finiteAt x).subset
  rintro f ⟨x,hx,hf⟩
  exact mem_iUnion₂.mpr ⟨x,hx,hf⟩

/-- The part of a cut's length in the triangles touching a vertex set. -/
def localCutLength {F : Set (V × Geometry.Schreier.Vertex a)} (finite : F.Finite)
    {S : Set (V × Geometry.Schreier.Vertex a)} (p : CutEdge v a S → EdgePosition) : ℝ :=
  ∑ f ∈ (touchingFaces_finite v a finite).toFinset, cutFaceLength v a S p f

/-- A bijection of the affected faces preserving their individual lengths
preserves the total length of the finite patch. -/
theorem localCutLength_eq_of_touchingFaces {b : G}
    {F : Set (V × Geometry.Schreier.Vertex a)} {E : Set (V × Geometry.Schreier.Vertex b)} (finite : F.Finite) (finiteE : E.Finite)
    {S : Set (V × Geometry.Schreier.Vertex a)} {T : Set (V × Geometry.Schreier.Vertex b)}
    (p : CutEdge v a S → EdgePosition) (q : CutEdge v b T → EdgePosition)
    (φ : CoverCell v a 3 → CoverCell v b 3) (injective : Set.InjOn φ (touchingFaces v a F))
    (onto : φ '' touchingFaces v a F = touchingFaces v b E)
    (same : ∀ f ∈ touchingFaces v a F, cutFaceLength v a S p f = cutFaceLength v b T q (φ f)) :
    localCutLength v a finite p = localCutLength v b finiteE q := by
  classical
  let faces := (touchingFaces_finite v a finite).toFinset
  let target := (touchingFaces_finite v b finiteE).toFinset
  have here {f} (hf : f ∈ faces) : f ∈ touchingFaces v a F := (touchingFaces_finite v a finite).mem_toFinset.mp hf
  have maps : faces.image φ = target := by
    ext f
    simp only [faces,target,Finset.mem_image,Set.Finite.mem_toFinset]
    exact Set.ext_iff.mp onto f
  change (∑ f ∈ faces, cutFaceLength v a S p f) = ∑ f ∈ target, cutFaceLength v b T q f
  rw [← maps,Finset.sum_image]
  · exact Finset.sum_congr rfl (fun f hf => same f (here hf))
  · intro f hf g hg eq
    exact injective (here hf) (here hg) eq

theorem localCutLength_map {F : Set (V × Geometry.Schreier.Vertex (1 : G))} (finite : F.Finite)
    (injective : Set.InjOn (identityGraphToCoset v a) (closedNeighborhood (liftedGraph v (1 : G)) F))
    {S : Set (V × Geometry.Schreier.Vertex (1 : G))} {T : Set (V × Geometry.Schreier.Vertex a)}
    (p : CutEdge v 1 S → EdgePosition) (q : CutEdge v a T → EdgePosition)
    (same : ∀ f ∈ touchingFaces v 1 F, cutFaceLength v 1 S p f =
      cutFaceLength v a T q (regularFaceProjection v a f)) :
    localCutLength v 1 finite p = localCutLength v a (finite.image (identityGraphToCoset v a)) q := by
  apply localCutLength_eq_of_touchingFaces v 1 finite (finite.image (identityGraphToCoset v a)) p q
    (regularFaceProjection v a) (regularFaceProjection_injOn v a injective) _ same
  ext f
  exact ⟨fun ⟨g,hg,eq⟩ => eq ▸ regularFaceProjection_map v a hg,regularFaceProjection_lift v a⟩

/-- For finite cuts with identical lengths outside the affected
triangles, global and local length comparisons agree. -/
theorem localCutLength_le_iff {F : Set (V × Geometry.Schreier.Vertex a)} (finite : F.Finite)
    {S T : Set (V × Geometry.Schreier.Vertex a)} (c : FiniteCut (liftedGraph v a) S)
    (d : FiniteCut (liftedGraph v a) T) (p : CutEdge v a S → EdgePosition) (q : CutEdge v a T → EdgePosition)
    (outside : ∀ f ∉ touchingFaces v a F, cutFaceLength v a S p f = cutFaceLength v a T q f) :
    localCutLength v a finite p ≤ localCutLength v a finite q ↔
      cutTotalLength v a c p ≤ cutTotalLength v a d q := by
  classical
  let patch := (touchingFaces_finite v a finite).toFinset
  let all := (cutFaces v a c ∪ cutFaces v a d) ∪ patch
  let rest := all \ patch
  have large : patch ⊆ all := Finset.subset_union_right
  have lenP := cutTotalLength_eq_sum v a c p all (Finset.subset_union_left.trans Finset.subset_union_left)
  have lenQ := cutTotalLength_eq_sum v a d q all (Finset.subset_union_right.trans Finset.subset_union_left)
  have splitP : cutTotalLength v a c p =
      (∑ f ∈ rest, cutFaceLength v a S p f) + localCutLength v a finite p := by
    rw [lenP]
    exact (Finset.sum_sdiff large).symm
  have splitQ : cutTotalLength v a d q =
      (∑ f ∈ rest, cutFaceLength v a T q f) + localCutLength v a finite q := by
    rw [lenQ]
    exact (Finset.sum_sdiff large).symm
  have unchanged : (∑ f ∈ rest, cutFaceLength v a S p f) = ∑ f ∈ rest, cutFaceLength v a T q f :=
    Finset.sum_congr rfl (fun f hf => outside f
      (mt (touchingFaces_finite v a finite).mem_toFinset.mpr (Finset.mem_sdiff.mp hf).2))
  rw [splitP,splitQ,unchanged,add_le_add_iff_left]

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.localCutLength_map
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.localCutLength_le_iff

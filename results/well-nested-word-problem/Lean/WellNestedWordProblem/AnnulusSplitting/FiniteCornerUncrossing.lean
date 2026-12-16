import WellNestedWordProblem.AnnulusSplitting.LocalCutMinimum
import WellNestedWordProblem.AnnulusSplitting.CutLengthUncrossing
import WNGraphFiniteCornerUncrossing

/-! The finite cut-and-paste comparison for a region of the difference
of two positioned cuts. Record the faces in the region, the vertices
whose colours change, and the common crossed edges whose positions
are sorted. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open scoped BigOperators

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusFiniteCornerUncrossing {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [DecidableEq V] [Group G] {K : AbstractSimplicialComplex V}
variable (v : Voltage K G)

local notation "Vertex" => (V × Geometry.Schreier.Vertex (1 : G))
local notation "D" => liftedGraph v (1 : G)
local notation "Edge" => (Vertex × Vertex)
local notation "Face" => CoverCell v (1 : G) 3

variable {A B U U' : Set (V × Geometry.Schreier.Vertex (1 : G))}
variable (pA : CutEdge v 1 A → EdgePosition) (pB : CutEdge v 1 B → EdgePosition)

private def selectivePositions (selected : Set Edge) (keep sort : EdgePosition → EdgePosition → EdgePosition)
    (included : crossingEdges D U ⊆ crossingEdges D A ∪ crossingEdges D B) : CutEdge v 1 U → EdgePosition := by
  classical
  exact fun e => mergeCutPositions pA pB (if e.val ∈ selected then sort else keep) included e

private theorem selectivePositions_keep_left {selected : Set Edge} {sort : EdgePosition → EdgePosition → EdgePosition}
    (included : crossingEdges D U ⊆ crossingEdges D A ∪ crossingEdges D B)
    (e : CutEdge v 1 U) (a : CutEdge v 1 A) (same : e.val = a.val) (no : e.val ∉ selected) :
    selectivePositions v pA pB selected (fun x _ => x) sort included e = pA a := by
  classical
  have ha : e.val ∈ crossingEdges D A := same.symm ▸ a.property
  unfold selectivePositions
  rw [ite_eq_right no]
  by_cases hb : e.val ∈ crossingEdges D B
  · rw [mergeCutPositions_both pA pB _ included e ha hb]
    exact congrArg pA (Subtype.ext same)
  · rw [mergeCutPositions_left pA pB _ included e ha hb]
    exact congrArg pA (Subtype.ext same)

private theorem selectivePositions_keep_right {selected : Set Edge} {sort : EdgePosition → EdgePosition → EdgePosition}
    (included : crossingEdges D U ⊆ crossingEdges D A ∪ crossingEdges D B)
    (e : CutEdge v 1 U) (b : CutEdge v 1 B) (same : e.val = b.val) (no : e.val ∉ selected) :
    selectivePositions v pA pB selected (fun _ y => y) sort included e = pB b := by
  classical
  have hb : e.val ∈ crossingEdges D B := same.symm ▸ b.property
  unfold selectivePositions
  rw [ite_eq_right no]
  by_cases ha : e.val ∈ crossingEdges D A
  · rw [mergeCutPositions_both pA pB _ included e ha hb]
    exact congrArg pB (Subtype.ext same)
  · rw [mergeCutPositions_right pA pB _ included e ha hb]
    exact congrArg pB (Subtype.ext same)

private theorem selectivePositions_eq_merge {selected : Set Edge} {keep sort : EdgePosition → EdgePosition → EdgePosition}
    (included : crossingEdges D U ⊆ crossingEdges D A ∪ crossingEdges D B)
    (other : crossingEdges D U' ⊆ crossingEdges D A ∪ crossingEdges D B)
    (e : CutEdge v 1 U) (d : CutEdge v 1 U') (same : e.val = d.val)
    (order : ∀ (ha : e.val ∈ crossingEdges D A) (hb : e.val ∈ crossingEdges D B),
      e.val ∉ selected → keep (pA ⟨e.val,ha⟩) (pB ⟨e.val,hb⟩) = sort (pA ⟨e.val,ha⟩) (pB ⟨e.val,hb⟩)) :
    selectivePositions v pA pB selected keep sort included e = mergeCutPositions pA pB sort other d := by
  classical
  obtain ⟨x,he⟩ := e
  obtain ⟨y,hd⟩ := d
  change x = y at same
  subst y
  by_cases chosen : x ∈ selected
  · simp [selectivePositions,chosen,mergeCutPositions]
  · by_cases ha : x ∈ crossingEdges D A <;> by_cases hb : x ∈ crossingEdges D B
    · simpa [selectivePositions,chosen,mergeCutPositions,ha,hb] using order ha hb chosen
    · simp [selectivePositions,mergeCutPositions,ha,hb]
    · simp [selectivePositions,mergeCutPositions,ha]
    · exact False.elim ((included he).elim ha hb)

variable [Fintype V]

/-- The first cut after exchanging a finite difference region. In the
selected faces it agrees with the intersection cut, and in the other
faces it agrees with the original first cut. -/
structure CornerCutReplacement {F C : Set Vertex} (faces : Set Face) (finite : F.Finite)
    (q : CutEdge v 1 (A \ C) → EdgePosition) : Prop where
  sameColors : ∀ x ∉ F, x ∈ A ↔ x ∈ A \ C
  samePositions : ∀ (e : CutEdge v 1 A) (d : CutEdge v 1 (A \ C)), e.val = d.val →
    e.val ∉ touchingEdges D F → pA e = q d
  sameWeight : localCutWeight D F A = localCutWeight D F (A \ C)
  sameLength : localCutLength v 1 finite pA = localCutLength v 1 finite q
  onFaces : ∀ f ∈ faces, CutFaceAgreement v 1 (A \ C) q (intersectionPositions pA pB) f
  offFaces : ∀ f ∉ faces, CutFaceAgreement v 1 (A \ C) q pA f

/-- Exchanging a finite difference region preserves each locally
shortest cut's weight and length. In particular a selected face in the
support cannot contain a transverse crossing. -/
theorem LocallyShortestRegularCut.compare_finite_corner
    (minA : LocallyShortestRegularCut v A pA) (minB : LocallyShortestRegularCut v B pB)
    {F C : Set Vertex} {L : Set Edge} {faces : Set Face} (finite : F.Finite)
    (vertexSupport : C ⊆ F) (edgeSupport : L ⊆ touchingEdges D F) (subset : C ⊆ A \ B)
    (closed : ∀ ⦃x y : Vertex⦄, x ∈ C → (liftedGraph v (1 : G)).Adj x y → y ∈ A \ B → y ∈ C)
    (whichVertices : ∀ (f : Face) (i : f.base.val),
      liftedCellVertex v 1 f i ∈ C ↔ f ∈ faces ∧ liftedCellVertex v 1 f i ∈ A \ B)
    (sort_on_face : ∀ f ∈ faces, ∀ (e : CutEdge v 1 A) (d : CutEdge v 1 B),
      e.val = d.val → (cutEdgeCell v 1 A e).Incidence f → pB d < pA e → e.val ∈ L)
    (keep_off_faces : ∀ f ∉ faces, ∀ i j : f.base.val,
      (liftedCellVertex v 1 f i,liftedCellVertex v 1 f j) ∉ L) :
    (∃ q : CutEdge v 1 (A \ C) → EdgePosition, CornerCutReplacement v pA pB faces finite q) ∧
      ∀ f ∈ faces, f ∈ touchingFaces v 1 F → ¬ cutFaceChordsCross v 1 pA pB f := by
  classical
  let _ := graphLocallyFinite v (1 : G)
  let left := crossingEdges_sdiff_corner_subset D subset closed
  let right := crossingEdges_union_corner_subset D subset closed
  let qA := selectivePositions v pA pB L (fun x _ => x) min left
  let qB := selectivePositions v pA pB L (fun _ y => y) max right
  have missing {e : Edge} (he : e ∉ touchingEdges D F) : e ∉ L := fun h => he (edgeSupport h)
  have sameColours (x) (hx : x ∉ F) : x ∈ A ↔ x ∈ A \ C :=
    ⟨fun h => ⟨h,fun hc => hx (vertexSupport hc)⟩,And.left⟩
  have samePositions (e : CutEdge v 1 A) (d : CutEdge v 1 (A \ C)) (eq : e.val = d.val)
      (he : e.val ∉ touchingEdges D F) : pA e = qA d :=
    (selectivePositions_keep_left v pA pB left d e eq.symm (missing (eq ▸ he))).symm
  have lowA := minA F finite (A \ C) qA sameColours samePositions
  have lowB := minB F finite (B ∪ C) qB
    (fun x hx => ⟨Or.inl,fun h => h.elim id (fun hc => (hx (vertexSupport hc)).elim)⟩)
    (fun e d eq he => (selectivePositions_keep_right v pA pB right d e eq.symm (missing (eq ▸ he))).symm)
  obtain ⟨wtA,wtB,noOpposed⟩ :=
    localCutWeight_uncross_difference_component D finite vertexSupport subset closed lowA.1 lowB.1
  have onFaces (g : Face) (hg : g ∈ faces) :
      CutFaceAgreement v 1 (A \ C) qA (intersectionPositions pA pB) g ∧
        CutFaceAgreement v 1 (B ∪ C) qB (unionPositions pA pB) g := by
    have corner (i : g.base.val) : liftedCellVertex v 1 g i ∈ C ↔ liftedCellVertex v 1 g i ∈ A \ B :=
      (whichVertices g i).trans (and_iff_right hg)
    have colourA (i : g.base.val) : liftedCellVertex v 1 g i ∈ A \ C ↔ liftedCellVertex v 1 g i ∈ A ∩ B := by
      constructor
      · rintro ⟨ia,out⟩
        exact ⟨ia,by by_contra no; exact out ((corner i).mpr ⟨ia,no⟩)⟩
      · rintro ⟨ia,ib⟩
        exact ⟨ia,fun h => (subset h).2 ib⟩
    have colourB (i : g.base.val) : liftedCellVertex v 1 g i ∈ B ∪ C ↔ liftedCellVertex v 1 g i ∈ A ∪ B := by
      constructor
      · rintro (ib | ic)
        · exact Or.inr ib
        · exact Or.inl (subset ic).1
      · rintro (ia | ib)
        · by_cases belongs : liftedCellVertex v 1 g i ∈ B
          · exact Or.inl belongs
          · exact Or.inr ((corner i).mpr ⟨ia,belongs⟩)
        · exact Or.inl ib
    have sort_needed (i j : g.base.val)
        (ha : (liftedCellVertex v 1 g i,liftedCellVertex v 1 g j) ∈ crossingEdges D A)
        (hb : (liftedCellVertex v 1 g i,liftedCellVertex v 1 g j) ∈ crossingEdges D B)
        (no : (liftedCellVertex v 1 g i,liftedCellVertex v 1 g j) ∉ L) : pA ⟨_,ha⟩ ≤ pB ⟨_,hb⟩ := by
      apply le_of_not_gt
      intro less
      let e : CutEdge v 1 A := ⟨_,ha⟩
      let d : CutEdge v 1 B := ⟨_,hb⟩
      have incident := (cutEdgeCell_incident_iff v 1 A (e := e) (f := g)).mpr ⟨i,j,rfl,rfl⟩
      exact no (sort_on_face g hg e d rfl incident less)
    refine ⟨⟨colourA,?_⟩,⟨colourB,?_⟩⟩
    ·
      intro i j hi hj
      apply selectivePositions_eq_merge v pA pB left crossingEdges_inter_subset _ _ rfl
      intro ha hb no
      exact (min_eq_left (sort_needed i j ha hb no)).symm
    ·
      intro i j hi hj
      apply selectivePositions_eq_merge v pA pB right crossingEdges_union_subset _ _ rfl
      intro ha hb no
      exact (max_eq_right (sort_needed i j ha hb no)).symm
  have selected (g : Face) (hg : g ∈ faces) :
      cutFaceLength v 1 (A \ C) qA g + cutFaceLength v 1 (B ∪ C) qB g ≤
      cutFaceLength v 1 A pA g + cutFaceLength v 1 B pB g ∧
      (cutFaceChordsCross v 1 pA pB g →
        cutFaceLength v 1 (A \ C) qA g + cutFaceLength v 1 (B ∪ C) qB g <
          cutFaceLength v 1 A pA g + cutFaceLength v 1 B pB g) := by
    rw [(onFaces g hg).1.length_eq,(onFaces g hg).2.length_eq]
    apply cutFaceLength_uncross_of_comparable v 1 pA pB g
    by_cases one : ∀ i : g.base.val, liftedCellVertex v 1 g i ∈ A → liftedCellVertex v 1 g i ∈ B
    · exact Or.inl one
    · push Not at one
      obtain ⟨i,ha,nb⟩ := one
      refine Or.inr fun j hb => ?_
      by_contra na
      have ne : i ≠ j := fun same => nb (same.symm ▸ hb)
      exact noOpposed ((whichVertices g i).mpr ⟨hg,ha,nb⟩) ⟨hb,na⟩ (liftedCellVertex_adj v 1 ne)
  have offFaces (g : Face) (hg : g ∉ faces) :
      CutFaceAgreement v 1 (A \ C) qA pA g ∧ CutFaceAgreement v 1 (B ∪ C) qB pB g := by
    have absent (i : g.base.val) : liftedCellVertex v 1 g i ∉ C := fun h => hg ((whichVertices g i).mp h).1
    have sameA (i : g.base.val) : liftedCellVertex v 1 g i ∈ A \ C ↔ liftedCellVertex v 1 g i ∈ A :=
      ⟨And.left,fun h => ⟨h,absent i⟩⟩
    have sameB (i : g.base.val) : liftedCellVertex v 1 g i ∈ B ∪ C ↔ liftedCellVertex v 1 g i ∈ B :=
      ⟨fun h => h.elim id (fun h => (absent i h).elim),Or.inl⟩
    refine ⟨⟨sameA,?_⟩,⟨sameB,?_⟩⟩
    ·
      intro i j hi hj
      exact selectivePositions_keep_left v pA pB left _ _ rfl (keep_off_faces g hg i j)
    ·
      intro i j hi hj
      exact selectivePositions_keep_right v pA pB right _ _ rfl (keep_off_faces g hg i j)
  let patch := (touchingFaces_finite v 1 finite).toFinset
  have faceOrder (g : Face) :
      cutFaceLength v 1 (A \ C) qA g + cutFaceLength v 1 (B ∪ C) qB g ≤
      cutFaceLength v 1 A pA g + cutFaceLength v 1 B pB g := by
    by_cases hg : g ∈ faces
    · exact (selected g hg).1
    · rw [(offFaces g hg).1.length_eq,(offFaces g hg).2.length_eq]
  have lowerA := lowA.2 wtA.symm
  have lowerB := lowB.2 wtB.symm
  have upper := Finset.sum_le_sum (s := patch) (fun g _ => faceOrder g)
  simp only [Finset.sum_add_distrib] at upper
  change localCutLength v 1 finite qA + localCutLength v 1 finite qB ≤
    localCutLength v 1 finite pA + localCutLength v 1 finite pB at upper
  have length : localCutLength v 1 finite pA = localCutLength v 1 finite qA :=
    le_antisymm lowerA (by linarith only [upper,lowerB])
  refine ⟨⟨qA,sameColours,samePositions,wtA.symm,length,fun f hf => (onFaces f hf).1,
    fun f hf => (offFaces f hf).1⟩,?_⟩
  intro f inRegion inSupport cross
  have strict := Finset.sum_lt_sum (s := patch) (fun g _ => faceOrder g)
    ⟨f,(touchingFaces_finite v 1 finite).mem_toFinset.mpr inSupport,(selected f inRegion).2 cross⟩
  simp only [Finset.sum_add_distrib] at strict
  exact strict.not_ge (add_le_add lowerA lowerB)

/-- A finite region of the difference of two locally shortest cuts
cannot contain a transverse crossing. -/
theorem LocallyShortestRegularCut.not_cross_in_finite_corner
    (minA : LocallyShortestRegularCut v A pA) (minB : LocallyShortestRegularCut v B pB)
    {F C : Set Vertex} {L : Set Edge} {faces : Set Face} (finite : F.Finite)
    (vertexSupport : C ⊆ F) (edgeSupport : L ⊆ touchingEdges D F) (subset : C ⊆ A \ B)
    (closed : ∀ ⦃x y : Vertex⦄, x ∈ C → (liftedGraph v (1 : G)).Adj x y → y ∈ A \ B → y ∈ C)
    (whichVertices : ∀ (f : Face) (i : f.base.val),
      liftedCellVertex v 1 f i ∈ C ↔ f ∈ faces ∧ liftedCellVertex v 1 f i ∈ A \ B)
    (sort_on_face : ∀ f ∈ faces, ∀ (e : CutEdge v 1 A) (d : CutEdge v 1 B),
      e.val = d.val → (cutEdgeCell v 1 A e).Incidence f → pB d < pA e → e.val ∈ L)
    (keep_off_faces : ∀ f ∉ faces, ∀ i j : f.base.val,
      (liftedCellVertex v 1 f i,liftedCellVertex v 1 f j) ∉ L)
    {f : Face} (inRegion : f ∈ faces) (inSupport : f ∈ touchingFaces v 1 F) :
    ¬ cutFaceChordsCross v 1 pA pB f :=
  (LocallyShortestRegularCut.compare_finite_corner v pA pB minA minB finite vertexSupport edgeSupport
    subset closed whichVertices sort_on_face keep_off_faces).2 f inRegion inSupport

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestRegularCut.not_cross_in_finite_corner

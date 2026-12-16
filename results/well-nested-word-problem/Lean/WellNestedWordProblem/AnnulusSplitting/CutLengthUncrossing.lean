import WellNestedWordProblem.AnnulusSplitting.CutTransverseCrossing
import WNGraphCutUncrossingPositions

/-! Comparing the lengths of cut arcs with their intersection and
union replacements in a lifted triangle. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.Geometry.NormalPattern WellNestedWordProblem.GraphEnds WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusCutLengthUncrossing {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [DecidableEq V] [Group G] {K : AbstractSimplicialComplex V}
variable (v : Voltage K G) (a : G) {A B S : Set (V × Geometry.Schreier.Vertex a)}

section MergeOnFace

variable (pA : CutEdge v a A → EdgePosition) (pB : CutEdge v a B → EdgePosition)
variable (combine : EdgePosition → EdgePosition → EdgePosition)
variable (included : crossingEdges (liftedGraph v a) S ⊆
  crossingEdges (liftedGraph v a) A ∪ crossingEdges (liftedGraph v a) B)
variable {f : CoverCell v a 3} {i j : f.base.val}
variable (iS : liftedCellVertex v a f i ∈ S) (jS : liftedCellVertex v a f j ∉ S)

private theorem merge_face_left (iA : liftedCellVertex v a f i ∈ A) (jA : liftedCellVertex v a f j ∉ A)
    (noB : ¬ (liftedCellVertex v a f i ∈ B ∧ liftedCellVertex v a f j ∉ B)) :
    mergeCutPositions pA pB combine included (faceCrossingEdge v a S iS jS) =
      pA (faceCrossingEdge v a A iA jA) :=
  mergeCutPositions_left pA pB combine included _ (faceCrossingEdge v a A iA jA).property
    (fun h => noB h.2)

private theorem merge_face_right
    (noA : ¬ (liftedCellVertex v a f i ∈ A ∧ liftedCellVertex v a f j ∉ A))
    (iB : liftedCellVertex v a f i ∈ B) (jB : liftedCellVertex v a f j ∉ B) :
    mergeCutPositions pA pB combine included (faceCrossingEdge v a S iS jS) =
      pB (faceCrossingEdge v a B iB jB) :=
  mergeCutPositions_right pA pB combine included _ (fun h => noA h.2)
    (faceCrossingEdge v a B iB jB).property

private theorem merge_face_both (iA : liftedCellVertex v a f i ∈ A) (jA : liftedCellVertex v a f j ∉ A)
    (iB : liftedCellVertex v a f i ∈ B) (jB : liftedCellVertex v a f j ∉ B) :
    mergeCutPositions pA pB combine included (faceCrossingEdge v a S iS jS) =
      combine (pA (faceCrossingEdge v a A iA jA)) (pB (faceCrossingEdge v a B iB jB)) :=
  mergeCutPositions_both pA pB combine included _
    (faceCrossingEdge v a A iA jA).property (faceCrossingEdge v a B iB jB).property

end MergeOnFace

/-- On a triangle with distinct nested mixed colourings, the two
replacement arcs have no greater total length. -/
theorem cutFaceLength_uncross_three_colors (pA : CutEdge v a A → EdgePosition)
    (pB : CutEdge v a B → EdgePosition) {f : CoverCell v a 3} {i j k : f.base.val}
    (iA : liftedCellVertex v a f i ∈ A) (iB : liftedCellVertex v a f i ∈ B)
    (jA : liftedCellVertex v a f j ∉ A) (jB : liftedCellVertex v a f j ∈ B)
    (kA : liftedCellVertex v a f k ∉ A) (kB : liftedCellVertex v a f k ∉ B) :
    (cutFaceLength v a (A ∩ B) (intersectionPositions pA pB) f +
        cutFaceLength v a (A ∪ B) (unionPositions pA pB) f ≤
      cutFaceLength v a A pA f + cutFaceLength v a B pB f) ∧
    (pB (faceCrossingEdge v a B iB kB) < pA (faceCrossingEdge v a A iA kA) →
      cutFaceLength v a (A ∩ B) (intersectionPositions pA pB) f +
          cutFaceLength v a (A ∪ B) (unionPositions pA pB) f <
        cutFaceLength v a A pA f + cutFaceLength v a B pB f) := by
  have ij : i ≠ j := fun eq => jA (eq ▸ iA)
  have ik : i ≠ k := fun eq => kA (eq ▸ iA)
  have jk : j ≠ k := fun eq => kB (eq ▸ jB)
  have left : (i,k) ≠ (i,j) := fun eq => jk (congrArg Prod.snd eq).symm
  have right : (i,k) ≠ (j,k) := fun eq => ij (congrArg Prod.fst eq)
  have iI : liftedCellVertex v a f i ∈ A ∩ B := ⟨iA,iB⟩
  have jI : liftedCellVertex v a f j ∉ A ∩ B := fun h => jA h.1
  have kI : liftedCellVertex v a f k ∉ A ∩ B := fun h => kA h.1
  have iU : liftedCellVertex v a f i ∈ A ∪ B := Or.inl iA
  have jU : liftedCellVertex v a f j ∈ A ∪ B := Or.inr jB
  have kU : liftedCellVertex v a f k ∉ A ∪ B := fun h => h.elim kA kB
  rw [← cutFaceLength_eq_dist v a A pA iA kA iA jA left,
    ← cutFaceLength_eq_dist v a B pB iB kB jB kB right,
    ← cutFaceLength_eq_dist v a (A ∩ B) (intersectionPositions pA pB) iI kI iI jI left,
    ← cutFaceLength_eq_dist v a (A ∪ B) (unionPositions pA pB) iU kU jU kU right]
  simp only [intersectionPositions,unionPositions]
  rw [merge_face_both v a pA pB min _ iI kI iA kA iB kB,
    merge_face_left v a pA pB min _ iI jI iA jA (fun h => h.2 jB),
    merge_face_both v a pA pB max _ iU kU iA kA iB kB,
    merge_face_right v a pA pB max _ jU kU (fun h => jA h.1) jB kB]
  have uv : triangleCorners f.base i ≠ triangleCorners f.base j :=
    fun eq => ij ((triangleCorners f.base).injective eq)
  have uw : triangleCorners f.base i ≠ triangleCorners f.base k :=
    fun eq => ik ((triangleCorners f.base).injective eq)
  have vw : triangleCorners f.base j ≠ triangleCorners f.base k :=
    fun eq => jk ((triangleCorners f.base).injective eq)
  refine ⟨dist_sum_sort_on_common_side uv uw vw _ _ _ _,?_⟩
  intro order
  simpa only [min_eq_right order.le,max_eq_left order.le] using
    dist_sum_lt_of_reversed_order_on_common_side uv uw vw _ _ order

/-- Identical mixed colourings with one inside vertex are compared by
sorting on the two incident sides directed away from that vertex. -/
theorem cutFaceLength_uncross_one_inside (pA : CutEdge v a A → EdgePosition)
    (pB : CutEdge v a B → EdgePosition) {f : CoverCell v a 3} {i j k : f.base.val}
    (iA : liftedCellVertex v a f i ∈ A) (iB : liftedCellVertex v a f i ∈ B)
    (jA : liftedCellVertex v a f j ∉ A) (jB : liftedCellVertex v a f j ∉ B)
    (kA : liftedCellVertex v a f k ∉ A) (kB : liftedCellVertex v a f k ∉ B) (jk : j ≠ k) :
    (cutFaceLength v a (A ∩ B) (intersectionPositions pA pB) f +
        cutFaceLength v a (A ∪ B) (unionPositions pA pB) f ≤
      cutFaceLength v a A pA f + cutFaceLength v a B pB f) ∧
    (((pA (faceCrossingEdge v a A iA jA) < pB (faceCrossingEdge v a B iB jB) ∧
        pB (faceCrossingEdge v a B iB kB) < pA (faceCrossingEdge v a A iA kA)) ∨
      (pB (faceCrossingEdge v a B iB jB) < pA (faceCrossingEdge v a A iA jA) ∧
        pA (faceCrossingEdge v a A iA kA) < pB (faceCrossingEdge v a B iB kB))) →
      cutFaceLength v a (A ∩ B) (intersectionPositions pA pB) f +
          cutFaceLength v a (A ∪ B) (unionPositions pA pB) f <
        cutFaceLength v a A pA f + cutFaceLength v a B pB f) := by
  have different : (i,j) ≠ (i,k) := fun eq => jk (congrArg Prod.snd eq)
  have iI : liftedCellVertex v a f i ∈ A ∩ B := ⟨iA,iB⟩
  have jI : liftedCellVertex v a f j ∉ A ∩ B := fun h => jA h.1
  have kI : liftedCellVertex v a f k ∉ A ∩ B := fun h => kA h.1
  have iU : liftedCellVertex v a f i ∈ A ∪ B := Or.inl iA
  have jU : liftedCellVertex v a f j ∉ A ∪ B := fun h => h.elim jA jB
  have kU : liftedCellVertex v a f k ∉ A ∪ B := fun h => h.elim kA kB
  rw [← cutFaceLength_eq_dist v a A pA iA jA iA kA different,
    ← cutFaceLength_eq_dist v a B pB iB jB iB kB different,
    ← cutFaceLength_eq_dist v a (A ∩ B) (intersectionPositions pA pB) iI jI iI kI different,
    ← cutFaceLength_eq_dist v a (A ∪ B) (unionPositions pA pB) iU jU iU kU different]
  simp only [intersectionPositions,unionPositions]
  rw [merge_face_both v a pA pB min _ iI jI iA jA iB jB,
    merge_face_both v a pA pB min _ iI kI iA kA iB kB,
    merge_face_both v a pA pB max _ iU jU iA jA iB jB,
    merge_face_both v a pA pB max _ iU kU iA kA iB kB]
  have ij : i ≠ j := fun eq => jA (eq ▸ iA)
  have ik : i ≠ k := fun eq => kA (eq ▸ iA)
  have uv : triangleCorners f.base i ≠ triangleCorners f.base j :=
    fun eq => ij ((triangleCorners f.base).injective eq)
  have uw : triangleCorners f.base i ≠ triangleCorners f.base k :=
    fun eq => ik ((triangleCorners f.base).injective eq)
  have vw : triangleCorners f.base j ≠ triangleCorners f.base k :=
    fun eq => jk ((triangleCorners f.base).injective eq)
  exact ⟨dist_sum_sort_from_corner uv uw vw _ _ _ _,dist_sum_sort_from_corner_lt uv uw vw⟩

/-- Identical mixed colourings with one outside vertex are compared by
sorting on the two sides directed towards that vertex. -/
theorem cutFaceLength_uncross_one_outside (pA : CutEdge v a A → EdgePosition)
    (pB : CutEdge v a B → EdgePosition) {f : CoverCell v a 3} {i j k : f.base.val}
    (iA : liftedCellVertex v a f i ∉ A) (iB : liftedCellVertex v a f i ∉ B)
    (jA : liftedCellVertex v a f j ∈ A) (jB : liftedCellVertex v a f j ∈ B)
    (kA : liftedCellVertex v a f k ∈ A) (kB : liftedCellVertex v a f k ∈ B) (jk : j ≠ k) :
    (cutFaceLength v a (A ∩ B) (intersectionPositions pA pB) f +
        cutFaceLength v a (A ∪ B) (unionPositions pA pB) f ≤
      cutFaceLength v a A pA f + cutFaceLength v a B pB f) ∧
    (((pA (faceCrossingEdge v a A jA iA) < pB (faceCrossingEdge v a B jB iB) ∧
        pB (faceCrossingEdge v a B kB iB) < pA (faceCrossingEdge v a A kA iA)) ∨
      (pB (faceCrossingEdge v a B jB iB) < pA (faceCrossingEdge v a A jA iA) ∧
        pA (faceCrossingEdge v a A kA iA) < pB (faceCrossingEdge v a B kB iB))) →
      cutFaceLength v a (A ∩ B) (intersectionPositions pA pB) f +
          cutFaceLength v a (A ∪ B) (unionPositions pA pB) f <
        cutFaceLength v a A pA f + cutFaceLength v a B pB f) := by
  have different : (j,i) ≠ (k,i) := fun eq => jk (congrArg Prod.fst eq)
  have iI : liftedCellVertex v a f i ∉ A ∩ B := fun h => iA h.1
  have jI : liftedCellVertex v a f j ∈ A ∩ B := ⟨jA,jB⟩
  have kI : liftedCellVertex v a f k ∈ A ∩ B := ⟨kA,kB⟩
  have iU : liftedCellVertex v a f i ∉ A ∪ B := fun h => h.elim iA iB
  have jU : liftedCellVertex v a f j ∈ A ∪ B := Or.inl jA
  have kU : liftedCellVertex v a f k ∈ A ∪ B := Or.inl kA
  rw [← cutFaceLength_eq_dist v a A pA jA iA kA iA different,
    ← cutFaceLength_eq_dist v a B pB jB iB kB iB different,
    ← cutFaceLength_eq_dist v a (A ∩ B) (intersectionPositions pA pB) jI iI kI iI different,
    ← cutFaceLength_eq_dist v a (A ∪ B) (unionPositions pA pB) jU iU kU iU different]
  simp only [intersectionPositions,unionPositions]
  rw [merge_face_both v a pA pB min _ jI iI jA iA jB iB,
    merge_face_both v a pA pB min _ kI iI kA iA kB iB,
    merge_face_both v a pA pB max _ jU iU jA iA jB iB,
    merge_face_both v a pA pB max _ kU iU kA iA kB iB]
  have ij : i ≠ j := fun eq => iA (eq.symm ▸ jA)
  have ik : i ≠ k := fun eq => iA (eq.symm ▸ kA)
  have uv : triangleCorners f.base i ≠ triangleCorners f.base j :=
    fun eq => ij ((triangleCorners f.base).injective eq)
  have uw : triangleCorners f.base i ≠ triangleCorners f.base k :=
    fun eq => ik ((triangleCorners f.base).injective eq)
  have vw : triangleCorners f.base j ≠ triangleCorners f.base k :=
    fun eq => jk ((triangleCorners f.base).injective eq)
  exact ⟨dist_sum_sort_towards_corner uv uw vw _ _ _ _,dist_sum_sort_towards_corner_lt uv uw vw⟩

private theorem cutFaceLength_merge_comm {T : Set (V × Geometry.Schreier.Vertex a)}
    (pA : CutEdge v a A → EdgePosition) (pB : CutEdge v a B → EdgePosition)
    (combine : EdgePosition → EdgePosition → EdgePosition) (commutes : ∀ x y, combine x y = combine y x)
    (included : crossingEdges (liftedGraph v a) S ⊆
      crossingEdges (liftedGraph v a) A ∪ crossingEdges (liftedGraph v a) B)
    (included' : crossingEdges (liftedGraph v a) T ⊆
      crossingEdges (liftedGraph v a) B ∪ crossingEdges (liftedGraph v a) A)
    (f : CoverCell v a 3)
    (colours : ∀ i : f.base.val, liftedCellVertex v a f i ∈ S ↔ liftedCellVertex v a f i ∈ T) :
    cutFaceLength v a S (mergeCutPositions pA pB combine included) f =
      cutFaceLength v a T (mergeCutPositions pB pA combine included') f := by
  classical
  apply cutFaceLength_congr_colors v a S _ _ f colours
  intro i j hi hj
  let e := faceCrossingEdge v a S hi hj
  have choices := included e.property
  have hTi := (colours i).mp hi
  have hTj := mt (colours j).mpr hj
  rcases choices with aEdge | bEdge
  · have ia : liftedCellVertex v a f i ∈ A := aEdge.2.1
    have ja : liftedCellVertex v a f j ∉ A := aEdge.2.2
    by_cases both : liftedCellVertex v a f i ∈ B ∧ liftedCellVertex v a f j ∉ B
    · rw [merge_face_both v a pA pB combine included hi hj ia ja both.1 both.2,
        merge_face_both v a pB pA combine included' hTi hTj both.1 both.2 ia ja]
      exact commutes _ _
    · rw [merge_face_left v a pA pB combine included hi hj ia ja both,
        merge_face_right v a pB pA combine included' hTi hTj both ia ja]
  · have ib : liftedCellVertex v a f i ∈ B := bEdge.2.1
    have jb : liftedCellVertex v a f j ∉ B := bEdge.2.2
    by_cases both : liftedCellVertex v a f i ∈ A ∧ liftedCellVertex v a f j ∉ A
    · rw [merge_face_both v a pA pB combine included hi hj both.1 both.2 ib jb,
        merge_face_both v a pB pA combine included' hTi hTj ib jb both.1 both.2]
      exact commutes _ _
    · rw [merge_face_right v a pA pB combine included hi hj both ib jb,
        merge_face_left v a pB pA combine included' hTi hTj ib jb both]

private theorem cutFaceLength_uncross_comm (pA : CutEdge v a A → EdgePosition)
    (pB : CutEdge v a B → EdgePosition) (f : CoverCell v a 3) :
    cutFaceLength v a (A ∩ B) (intersectionPositions pA pB) f +
        cutFaceLength v a (A ∪ B) (unionPositions pA pB) f =
      cutFaceLength v a (B ∩ A) (intersectionPositions pB pA) f +
        cutFaceLength v a (B ∪ A) (unionPositions pB pA) f := by
  apply congrArg₂ (· + ·)
  · exact cutFaceLength_merge_comm v a pA pB min min_comm _ _ f (fun _ => and_comm)
  · exact cutFaceLength_merge_comm v a pA pB max max_comm _ _ f (fun _ => or_comm)

private theorem cutFaceLength_uncross_constant (pA : CutEdge v a A → EdgePosition)
    (pB : CutEdge v a B → EdgePosition) (f : CoverCell v a 3)
    (constant : (∀ i : f.base.val, liftedCellVertex v a f i ∈ A) ∨
      (∀ i : f.base.val, liftedCellVertex v a f i ∉ A)) :
    cutFaceLength v a (A ∩ B) (intersectionPositions pA pB) f +
        cutFaceLength v a (A ∪ B) (unionPositions pA pB) f =
      cutFaceLength v a A pA f + cutFaceLength v a B pB f := by
  rcases constant with all | none
  · have eraseA := cutFaceLength_eq_zero_of_no_crossing v a A pA f
      (fun i j => iff_of_true (all i) (all j))
    have eraseU := cutFaceLength_eq_zero_of_no_crossing v a (A ∪ B) (unionPositions pA pB) f
      (fun i j => iff_of_true (Or.inl (all i)) (Or.inl (all j)))
    rw [eraseA,eraseU,add_zero,zero_add]
    refine (cutFaceLength_congr_colors v a B pB (intersectionPositions pA pB) f
      (fun i => ⟨fun hb => ⟨all i,hb⟩,And.right⟩) ?_).symm
    intro i j ib jb
    exact (merge_face_right v a (S := A ∩ B) pA pB min _ ⟨all i,ib⟩ (fun h => jb h.2)
      (fun h => h.2 (all j)) ib jb).symm
  · have eraseA := cutFaceLength_eq_zero_of_no_crossing v a A pA f
      (fun i j => iff_of_false (none i) (none j))
    have eraseI := cutFaceLength_eq_zero_of_no_crossing v a (A ∩ B) (intersectionPositions pA pB) f
      (fun i j => iff_of_false (fun h => none i h.1) (fun h => none j h.1))
    rw [eraseA,eraseI,zero_add,zero_add]
    refine (cutFaceLength_congr_colors v a B pB (unionPositions pA pB) f
      (fun i => ⟨Or.inr,fun h => h.resolve_left (none i)⟩) ?_).symm
    intro i j ib jb
    exact (merge_face_right v a (S := A ∪ B) pA pB max _ (Or.inr ib) (fun h => h.elim (none j) jb)
      (fun h => none i h.1) ib jb).symm

theorem exists_third_vertex (f : CoverCell v a 3) {i k : f.base.val} (different : i ≠ k) :
    ∃ j : f.base.val, i ≠ j ∧ k ≠ j := by
  have third (u w : IdealTriangle.Corner) (ne : u ≠ w) :
      ∃ v : IdealTriangle.Corner, u ≠ v ∧ w ≠ v := by
    cases u <;> cases w <;>
      first
      | exact (ne rfl).elim
      | exact ⟨.zero,by decide,by decide⟩
      | exact ⟨.one,by decide,by decide⟩
      | exact ⟨.infinity,by decide,by decide⟩
  let e := triangleCorners f.base
  obtain ⟨b,hb,kb⟩ := third (e i) (e k) (fun hit => different (e.injective hit))
  exact ⟨e.symm b,fun hi => hb (hi ▸ (e.apply_symm_apply b)),
    fun hk => kb (hk ▸ (e.apply_symm_apply b))⟩

private theorem cutFaceLength_uncross_ordered (pA : CutEdge v a A → EdgePosition)
    (pB : CutEdge v a B → EdgePosition) (f : CoverCell v a 3)
    (included : ∀ i : f.base.val, liftedCellVertex v a f i ∈ A → liftedCellVertex v a f i ∈ B) :
    (cutFaceLength v a (A ∩ B) (intersectionPositions pA pB) f +
        cutFaceLength v a (A ∪ B) (unionPositions pA pB) f ≤
      cutFaceLength v a A pA f + cutFaceLength v a B pB f) ∧
    (cutFaceChordsCross v a pA pB f →
      cutFaceLength v a (A ∩ B) (intersectionPositions pA pB) f +
          cutFaceLength v a (A ∪ B) (unionPositions pA pB) f <
        cutFaceLength v a A pA f + cutFaceLength v a B pB f) := by
  classical
  by_cases constantA : (∀ i : f.base.val, liftedCellVertex v a f i ∈ A) ∨
      (∀ i : f.base.val, liftedCellVertex v a f i ∉ A)
  · exact ⟨(cutFaceLength_uncross_constant v a pA pB f constantA).le,
      fun cross => (cutFaceChordsCross_not_constant v a cross constantA).elim⟩
  by_cases constantB : (∀ i : f.base.val, liftedCellVertex v a f i ∈ B) ∨
      (∀ i : f.base.val, liftedCellVertex v a f i ∉ B)
  · refine ⟨?_,fun cross => (cutFaceChordsCross_not_constant v a
      (cutFaceChordsCross_symm v a cross) constantB).elim⟩
    rw [cutFaceLength_uncross_comm v a pA pB f,cutFaceLength_uncross_constant v a pB pA f constantB,
      add_comm]
  obtain ⟨i,iA⟩ : ∃ i : f.base.val, liftedCellVertex v a f i ∈ A := by
    by_contra! absent
    exact constantA (Or.inr absent)
  obtain ⟨k,kB⟩ : ∃ k : f.base.val, liftedCellVertex v a f k ∉ B := by
    by_contra! absent
    exact constantB (Or.inl absent)
  have iB := included i iA
  have kA := mt (included k) kB
  have ik : i ≠ k := fun hit => kA (hit ▸ iA)
  have corners {x y : f.base.val} (different : x ≠ y) :
      triangleCorners f.base x ≠ triangleCorners f.base y :=
    fun hit => different ((triangleCorners f.base).injective hit)
  by_cases middle : ∃ j : f.base.val, liftedCellVertex v a f j ∈ B ∧ liftedCellVertex v a f j ∉ A
  · obtain ⟨j,jB,jA⟩ := middle
    have ij : i ≠ j := fun eq => jA (eq ▸ iA)
    have jk : j ≠ k := fun eq => kB (eq ▸ jB)
    have comparison := cutFaceLength_uncross_three_colors v a pA pB iA iB jA jB kA kB
    refine ⟨comparison.1,fun crossing => comparison.2 ?_⟩
    have endpoints := cutFaceChordsCross_at_edges v a crossing iA kA iA jA iB kB jB kB
      (fun equal => jk (congrArg Prod.snd equal).symm)
      (fun equal => ij (congrArg Prod.fst equal))
    exact reversed_order_on_common_side_of_sideProduct_neg (corners ij) (corners ik) (corners jk)
      endpoints.1
  have same (j : f.base.val) : liftedCellVertex v a f j ∈ B → liftedCellVertex v a f j ∈ A :=
    fun jb => by_contra (fun ja => middle ⟨j,jb,ja⟩)
  obtain ⟨j,ij,kj⟩ := exists_third_vertex v a f ik
  by_cases jA : liftedCellVertex v a f j ∈ A
  · have jB := included j jA
    have comparison := cutFaceLength_uncross_one_outside v a pA pB kA kB iA iB jA jB ij
    refine ⟨comparison.1,fun crossing => comparison.2 ?_⟩
    have distinct : (i,k) ≠ (j,k) := fun equal => ij (congrArg Prod.fst equal)
    have endpoints := cutFaceChordsCross_at_edges v a crossing iA kA jA kA iB kB jB kB distinct distinct
    exact opposite_orders_towards_corner_of_sideProduct_neg (corners ik.symm) (corners kj) (corners ij)
      endpoints.1
  · have jB := mt (same j) jA
    have comparison := cutFaceLength_uncross_one_inside v a pA pB iA iB kA kB jA jB kj
    refine ⟨comparison.1,fun crossing => comparison.2 ?_⟩
    have distinct : (i,k) ≠ (i,j) := fun equal => kj (congrArg Prod.snd equal)
    have endpoints := cutFaceChordsCross_at_edges v a crossing iA kA iA jA iB kB iB jB distinct distinct
    exact opposite_orders_from_corner_of_sideProduct_neg (corners ik) (corners ij) (corners kj) endpoints.1

/-- Sorting the endpoints compares the lengths whenever the two
colourings are comparable on the vertices of this triangle. -/
theorem cutFaceLength_uncross_of_comparable (pA : CutEdge v a A → EdgePosition)
    (pB : CutEdge v a B → EdgePosition) (f : CoverCell v a 3)
    (comparison : (∀ i : f.base.val, liftedCellVertex v a f i ∈ A → liftedCellVertex v a f i ∈ B) ∨
      (∀ i : f.base.val, liftedCellVertex v a f i ∈ B → liftedCellVertex v a f i ∈ A)) :
    (cutFaceLength v a (A ∩ B) (intersectionPositions pA pB) f +
        cutFaceLength v a (A ∪ B) (unionPositions pA pB) f ≤
      cutFaceLength v a A pA f + cutFaceLength v a B pB f) ∧
    (cutFaceChordsCross v a pA pB f →
      cutFaceLength v a (A ∩ B) (intersectionPositions pA pB) f +
          cutFaceLength v a (A ∪ B) (unionPositions pA pB) f <
        cutFaceLength v a A pA f + cutFaceLength v a B pB f) := by
  rcases comparison with incl | incl
  · exact cutFaceLength_uncross_ordered v a pA pB f incl
  · rw [cutFaceLength_uncross_comm v a pA pB f,add_comm (cutFaceLength v a A pA f)]
    have order := cutFaceLength_uncross_ordered v a pB pA f incl
    exact ⟨order.1,fun crossing => order.2 (cutFaceChordsCross_symm v a crossing)⟩

private theorem cutFaceLength_uncross (pA : CutEdge v a A → EdgePosition)
    (pB : CutEdge v a B → EdgePosition) (f : CoverCell v a 3)
    (noEdge : ∀ ⦃x y : V × Geometry.Schreier.Vertex a⦄, x ∈ A \ B → y ∈ B \ A →
      ¬ (liftedGraph v a).Adj x y) :
    let before := cutFaceLength v a A pA f + cutFaceLength v a B pB f
    let after := cutFaceLength v a (A ∩ B) (intersectionPositions pA pB) f +
      cutFaceLength v a (A ∪ B) (unionPositions pA pB) f
    after ≤ before ∧ (cutFaceChordsCross v a pA pB f → after < before) := by
  let F := Set.range (liftedCellVertex v a f)
  have clique : F.Pairwise (liftedGraph v a).Adj := by
    rintro x ⟨i,rfl⟩ y ⟨j,rfl⟩ h
    exact liftedCellVertex_adj v a (fun eq => h (congrArg _ eq))
  apply cutFaceLength_uncross_of_comparable v a pA pB f
  rcases comparable_on_clique_of_no_adj_between_differences clique noEdge with incl | incl
  · exact Or.inl (fun i ina => incl ⟨⟨i,rfl⟩,ina⟩)
  · exact Or.inr (fun i inb => incl ⟨⟨i,rfl⟩,inb⟩)

/-- Sorting the endpoints into the intersection and union does not
increase the total length in any lifted triangle. -/
theorem cutFaceLength_uncross_le (pA : CutEdge v a A → EdgePosition)
    (pB : CutEdge v a B → EdgePosition) (f : CoverCell v a 3)
    (noEdge : ∀ ⦃x y : V × Geometry.Schreier.Vertex a⦄, x ∈ A \ B → y ∈ B \ A →
      ¬ (liftedGraph v a).Adj x y) :
    cutFaceLength v a (A ∩ B) (intersectionPositions pA pB) f +
        cutFaceLength v a (A ∪ B) (unionPositions pA pB) f ≤
      cutFaceLength v a A pA f + cutFaceLength v a B pB f :=
  (cutFaceLength_uncross v a pA pB f noEdge).1

theorem cutFaceLength_uncross_lt_of_transverse_crossing (pA : CutEdge v a A → EdgePosition)
    (pB : CutEdge v a B → EdgePosition) (f : CoverCell v a 3)
    (noEdge : ∀ ⦃x y : V × Geometry.Schreier.Vertex a⦄, x ∈ A \ B → y ∈ B \ A →
      ¬ (liftedGraph v a).Adj x y) (crossing : cutFaceChordsCross v a pA pB f) :
    cutFaceLength v a (A ∩ B) (intersectionPositions pA pB) f +
        cutFaceLength v a (A ∪ B) (unionPositions pA pB) f <
      cutFaceLength v a A pA f + cutFaceLength v a B pB f :=
  (cutFaceLength_uncross v a pA pB f noEdge).2 crossing

end
end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.cutFaceLength_uncross_three_colors
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.cutFaceLength_uncross_one_inside
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.cutFaceLength_uncross_one_outside
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.cutFaceLength_uncross_le
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.cutFaceLength_uncross_lt_of_transverse_crossing

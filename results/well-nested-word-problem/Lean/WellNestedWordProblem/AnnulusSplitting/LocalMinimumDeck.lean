import WellNestedWordProblem.AnnulusSplitting.LocalCutMinimum
import WellNestedWordProblem.AnnulusSplitting.GeodesicDeck

/-! An equivariant permutation of the sheets transports finite replacements
and preserves the two local comparisons defining a shortest cut. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusLocalMinimumDeck {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G] {K : AbstractSimplicialComplex V}
variable (v : Voltage K G) (a : G)
variable (σ : Equiv.Perm (Geometry.Schreier.Vertex a))
variable (action : ∀ (g : G) (x : Geometry.Schreier.Vertex a), σ (Voltage.rightAct g x) = Voltage.rightAct g (σ x))

local notation "SheetVertices" => sheetVertexEquiv (V := V) a σ

include action in
private theorem symm_sheet_action (g : G) (x : Geometry.Schreier.Vertex a) :
    σ.symm (Voltage.rightAct g x) = Voltage.rightAct g (σ.symm x) := by
  apply σ.injective
  rw [σ.apply_symm_apply, action, σ.apply_symm_apply]

private def sheetFaceEquiv : Equiv.Perm (CoverCell v a 3) where
  toFun := LiftedCell.mapSheet σ action
  invFun := LiftedCell.mapSheet σ.symm (symm_sheet_action a σ action)
  left_inv f := by
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < f.base.val.card by rw [f.base.property.2]; decide)
    exact LiftedCell.eq_of_base_and_sheet rfl hi hi (σ.symm_apply_apply _)
  right_inv f := by
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < f.base.val.card by rw [f.base.property.2]; decide)
    exact LiftedCell.eq_of_base_and_sheet rfl hi hi (σ.apply_symm_apply _)

include action in
/-- Local length is preserved by transporting a cut and its positions
with an equivariant permutation of the sheets. -/
theorem localCutLength_sheetEquiv {F S T : Set (V × Geometry.Schreier.Vertex a)} (finite : F.Finite)
    (p : CutEdge v a S → EdgePosition) (q : CutEdge v a T → EdgePosition)
    (colours : ∀ x, x ∈ S ↔ SheetVertices x ∈ T)
    (positions : ∀ (e : CutEdge v a S) (d : CutEdge v a T),
      (SheetVertices e.val.1, SheetVertices e.val.2) = d.val → p e = q d) :
    localCutLength v a finite p = localCutLength v a (finite.image SheetVertices) q := by
  let φ := sheetFaceEquiv v a σ action
  apply localCutLength_eq_of_touchingFaces v a finite (finite.image SheetVertices) p q φ φ.injective.injOn
  · ext f
    constructor
    · rintro ⟨t, ⟨x, hx, atT⟩, rfl⟩
      exact ⟨SheetVertices x, mem_image_of_mem _ hx, ⟨atT.member, congrArg σ atT.sheet⟩⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, atF⟩
      refine ⟨φ.symm f, ⟨x, hx, ⟨atF.member, ?_⟩⟩, φ.apply_symm_apply f⟩
      exact (congrArg σ.symm atF.sheet).trans (σ.symm_apply_apply x.2)
  · intro f _
    apply cutFaceLength_mapSheet v a S σ action p q f
      (fun i => colours (liftedCellVertex v a f i))
    intro i j hi hj
    exact positions _ _ rfl

variable {U : Set (V × Geometry.Schreier.Vertex (1 : G))}

/-- Every finite competitor for a pulled-back cut gives a competitor
with the same local weight and length for the original cut. -/
theorem LocallyShortestRegularCut.sheetPullback (σ : Equiv.Perm (Geometry.Schreier.Vertex (1 : G)))
    (action : ∀ (g : G) (x : Geometry.Schreier.Vertex (1 : G)), σ (Voltage.rightAct g x) = Voltage.rightAct g (σ x))
    {p : CutEdge v 1 U → EdgePosition} (minimum : LocallyShortestRegularCut v U p) :
    LocallyShortestRegularCut v (sheetVertexEquiv 1 σ ⁻¹' U) (p ∘ sheetCutEdgeEquiv v 1 σ action) := by
  intro F finite W q outside positions
  let D := liftedGraph v (1 : G)
  let H := sheetVertexEquiv (V := V) 1 σ
  let u := sheetCutEdgeEquiv v 1 σ action (S := U)
  let T := H.symm ⁻¹' W
  let t := sheetCutEdgeEquiv v 1 σ.symm (symm_sheet_action 1 σ action) (S := W)
  let r := q ∘ t
  let π : D →g D := ⟨H, fun adj => (sheetVertexEquiv_adj_iff v 1 σ action).mpr adj⟩
  have lift {x y} (adj : D.Adj (π x) y) : ∃ z, D.Adj x z ∧ π z = y := by
    refine ⟨H.symm y, (sheetVertexEquiv_adj_iff v 1 σ action).mp ?_, H.apply_symm_apply y⟩
    change D.Adj (H x) (H (H.symm y))
    change D.Adj (H x) y at adj
    simpa only [H.apply_symm_apply] using adj
  have colours (x) : x ∈ W ↔ H x ∈ T := by
    change x ∈ W ↔ H.symm (H x) ∈ W
    rw [H.symm_apply_apply]
  have outsideT (y) (hy : y ∉ H '' F) : y ∈ U ↔ y ∈ T := by
    have before : H.symm y ∉ F := fun h => hy ⟨_, h, H.apply_symm_apply y⟩
    have compare := outside (H.symm y) before
    change H (H.symm y) ∈ U ↔ H.symm y ∈ W at compare
    change y ∈ U ↔ H.symm y ∈ W
    simpa only [H.apply_symm_apply] using compare
  have positionsT (e : CutEdge v 1 U) (f : CutEdge v 1 T) (same : e.val = f.val)
      (outside : e.val ∉ touchingEdges D (H '' F)) : p e = r f := by
    have matched : (u.symm e).val = (t f).val := by
      change (H.symm e.val.1, H.symm e.val.2) = (H.symm f.val.1, H.symm f.val.2)
      rw [same]
    have avoids : (u.symm e).val ∉ touchingEdges D F := by
      intro hit
      have image := touchingEdges_map π hit
      change (u (u.symm e)).val ∈ touchingEdges D (H '' F) at image
      exact outside (u.apply_symm_apply e ▸ image)
    have equal := positions (u.symm e) (t f) matched avoids
    change p (u (u.symm e)) = r f at equal
    rwa [u.apply_symm_apply] at equal
  have min := minimum (H '' F) (finite.image H) T r outsideT positionsT
  have weightU : localCutWeight D F (H ⁻¹' U) = localCutWeight D (H '' F) U :=
    localCutWeight_map π lift H.injective.injOn (fun _ _ => Iff.rfl)
  have weightW : localCutWeight D F W = localCutWeight D (H '' F) T :=
    localCutWeight_map π lift H.injective.injOn (fun x _ => colours x)
  refine ⟨weightU.le.trans (min.1.trans weightW.ge), fun equal => ?_⟩
  have lengthU := localCutLength_sheetEquiv v 1 σ action finite (p ∘ u) p
    (fun _ => Iff.rfl) (fun e f hit => congrArg p (Subtype.ext hit))
  have lengthW := localCutLength_sheetEquiv v 1 σ action finite q r colours (by
    intro e f hit
    apply congrArg q
    apply Subtype.ext
    change e.val = (H.symm f.val.1, H.symm f.val.2)
    rw [← hit, H.symm_apply_apply, H.symm_apply_apply])
  exact lengthU.le.trans ((min.2 (weightU.symm.trans (equal.trans weightW))).trans lengthW.ge)

/-- A deck translate of any locally shortest positioned cut is locally shortest. -/
theorem LocallyShortestRegularCut.deckPullback (g : G)
    {p : CutEdge v 1 U → EdgePosition} (minimum : LocallyShortestRegularCut v U p) :
    LocallyShortestRegularCut v (translateVertex g ⁻¹' U)
      (p ∘ sheetCutEdgeEquiv v 1 (identityDeckSheet g) (identityDeckSheet_action g)) :=
  minimum.sheetPullback v (identityDeckSheet g) (identityDeckSheet_action g)

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestRegularCut.deckPullback

import WellNestedWordProblem.AnnulusSplitting.FragmentFaceProjection

/-! In the interiors of the lifted faces, a point of the initial
fragment can belong to only one piece in a family of fixed face lifts. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set MeasureTheory WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusFragmentOverlap {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {a g : G}
variable {A : PositionedRegularCut v a} {i : Bool} {n m : ℤ} {f d : CoverCell v 1 3}

local notation "π(" b ")" => v.mapTotalSheet (identityCosetToCoset b)
local notation "down" => LiftedCell.mapSheet (identityCosetToCoset g) (identityCosetToCoset_equivariant g)
local notation "Cover" => CosetCover v (1 : G)

namespace ClippedOrbitFaceArc

variable (B : ClippedOrbitFaceArc A g i n f) (C : ClippedOrbitFaceArc A g i m d)

private theorem projected_face_eq_of_interior_hit {t u : unitInterval}
    (insideT : (t : ℝ) ∈ Ioo 0 1) (insideU : (u : ℝ) ∈ Ioo 0 1)
    (hit : π(g) (B.point t) = π(g) (C.point u)) :
    down f = down d := by
  have same (z : V) : (B.point t).1.val z = (C.point u).1.val z :=
    congrArg (fun x : CosetCover v g => x.1.val z) hit
  have base : f.base = d.base := by
    apply Subtype.ext
    ext k
    rw [← B.interior_support t insideT k, ← C.interior_support u insideU k, same k]
  have inChart := (v.mapTotalSheet_realization (identityCosetToCoset g) (identityCosetToCoset_equivariant g)
    f (by decide) (simplexPath B.start B.finish t)).symm.trans
    (hit.trans (v.mapTotalSheet_realization (identityCosetToCoset g) (identityCosetToCoset_equivariant g)
      d (by decide) (simplexPath C.start C.finish u)))
  obtain ⟨k, inF⟩ := Finset.card_pos.mp (show 0 < f.base.val.card by rw [f.base.property.2]; decide)
  have inD : k ∈ d.base.val := base ▸ inF
  have sheet := (down f).sheetAt_realization (by decide) (simplexPath B.start B.finish t) ⟨k,inF⟩
  rw [inChart, (down d).sheetAt_realization (by decide) (simplexPath C.start C.finish u) ⟨k,inD⟩] at sheet
  exact LiftedCell.eq_of_base_and_sheet base inF inD sheet.symm

private theorem project_initialPoint (t : unitInterval) : π(g) (B.initialPoint t) = π(g) (B.point t) :=
  ((mapTotalSheet_identityCosetToCoset_equal_iff g _ _).mpr
    ⟨-n, by rw [zpow_neg]; rfl⟩).symm

/-- When the lift of each quotient face is fixed, a common interior
point on the initial fragment determines the face and translate. -/
theorem face_and_index_eq_of_initialPoint_eq
    (live : Function.Injective (fun k : ℤ => g ^ k))
    (fixed : down f = down d → f = d) {t u : unitInterval}
    (insideT : (t : ℝ) ∈ Ioo 0 1) (insideU : (u : ℝ) ∈ Ioo 0 1)
    (hit : B.initialPoint t = C.initialPoint u) : f = d ∧ n = m := by
  have projected : π(g) (B.point t) = π(g) (C.point u) :=
    (B.project_initialPoint t).symm.trans ((congrArg π(g) hit).trans (C.project_initialPoint u))
  have face := fixed (B.projected_face_eq_of_interior_hit C insideT insideU projected)
  refine ⟨face, ?_⟩
  subst d
  have points : B.point t = C.point u :=
    congrArg (f.realization (by decide)) (Subtype.ext (congrArg (fun x : CosetCover v g => x.1.val) projected))
  have sameSheet := congrArg (fun x : Cover => x.2.out) hit
  obtain ⟨k, _⟩ := Finset.card_pos.mp (show 0 < f.base.val.card by rw [f.base.property.2]; decide)
  change (translateVertex (g ^ n)⁻¹ (k,(B.point t).2)).2.out =
    (translateVertex (g ^ m)⁻¹ (k,(C.point u).2)).2.out at sameSheet
  rw [translated_vertex_out, translated_vertex_out, ← points] at sameSheet
  exact live (inv_injective (mul_right_cancel sameSheet))

end ClippedOrbitFaceArc

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

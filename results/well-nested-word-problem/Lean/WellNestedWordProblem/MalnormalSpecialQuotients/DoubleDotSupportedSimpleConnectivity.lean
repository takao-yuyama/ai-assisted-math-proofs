import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotSupportedSignedSquares
import WellNestedWordProblem.MalnormalSpecialQuotients.ChamberSquareRealization
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinConvexSquareIntegration

/-! The face order of the lifted cubes supported in a convex
developed set is simply connected. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.SupportedCubes

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.FacePotentials WellNestedWordProblem.CubicalGeometry.SquarePaths
noncomputable section

variable {L V : Type} {E : L → L → Prop} {X : Local E V} [Finite L] [Finite V]
variable {o : V} {S : Set (Artin E)} (inside : S ⊆ Development.sites X o)
local instance instDecidableEqHyperplane_wNMSQTDoubleDotSupportedSimpleConnectivity : DecidableEq (Hyperplane X) := Classical.decEq _

private abbrev Under (C : SupportedCubes S (X := X) (o,0)) :=
  {x : S // vertex inside x ≤ C}

variable (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)

private def atCorner (C : SupportedCubes S (X := X) (o,0)) (s : Finset (Hyperplane X))
    (hs : s ⊆ C.val.face.axes) : Under inside C :=
  ⟨coordinateAt C s hs,vertex_below_corner inside sy ir C s hs⟩

private def wallUnderEdge (C : SupportedCubes S (X := X) (o,0)) (x y : Under inside C) : Prop :=
  ∃ edge : Step E x.val.val y.val.val,signedEdge inside edge ≤ C

private theorem from_initial_corner (C : SupportedCubes S (X := X) (o,0)) (s : Finset (Hyperplane X))
    (hs : s ⊆ C.val.face.axes) :
    Relation.EqvGen (wallUnderEdge inside C) (atCorner inside sy ir C ∅ (Finset.empty_subset _))
      (atCorner inside sy ir C s hs) := by
  induction s using Finset.induction_on with
  | empty => exact .refl _
  | @insert h s off ih =>
    have sub : s ⊆ C.val.face.axes := (Finset.subset_insert h s).trans hs
    have ha : h ∈ C.val.face.axes := hs (Finset.mem_insert_self _ _)
    obtain ⟨hop,edge⟩ := positive_edge_below_corners inside sy ir C s sub h ha off hs
    have step : Step E (coordinateAt C s sub).val (coordinateAt C (insert h s) hs).val :=
      ⟨(color X h,true),hop⟩
    have one : wallUnderEdge inside C (atCorner inside sy ir C s sub) (atCorner inside sy ir C (insert h s) hs) := by
      refine ⟨step,?_⟩
      change signedEdge inside (x := coordinateAt C s sub) (y := coordinateAt C (insert h s) hs) step ≤ C
      exact (congrArg (fun F => F ≤ C) (signed_edge_eq inside step (color X h,true) hop)).mpr edge
    exact .trans _ _ _ (ih sub) (.rel _ _ one)

private theorem face_anchors_joined {A C : SupportedCubes S (X := X) (o,0)} (h : A ≤ C) :
    Relation.EqvGen (wallUnderEdge inside C)
      ⟨coordinateAt A ∅ (Finset.empty_subset _),(vertex_below_corner inside sy ir A ∅ (Finset.empty_subset _)).trans h⟩
      (atCorner inside sy ir C ∅ (Finset.empty_subset _)) := by
  obtain ⟨face,read⟩ := (Cube.le_iff_coordinates sy ir A.val C.val).mp h
  let s := Cube.offset face
  let sub := Cube.offset_sub face
  have shade : coordinateAt A ∅ (Finset.empty_subset _) = coordinateAt C s sub := by
    apply Subtype.ext
    change Cube.coordinate A.val * A.val.face.product ∅ _ = Cube.coordinate C.val * C.val.face.product s sub
    rw [Cube.product_empty,mul_one,read,←Cube.word_face,inv_mul_cancel_right]
  have anchor :
      (⟨coordinateAt A ∅ (Finset.empty_subset _),(vertex_below_corner inside sy ir A ∅ (Finset.empty_subset _)).trans h⟩ :
        Under inside C) = atCorner inside sy ir C s sub := Subtype.ext shade
  exact (congrArg (fun v => Relation.EqvGen (wallUnderEdge inside C) v
    (atCorner inside sy ir C ∅ (Finset.empty_subset _))) anchor).mpr
      (.symm _ _ (from_initial_corner inside sy ir C s sub))

include inside sy ir in
/-- The fundamental group of any based supported component is
trivial if its coordinate set is convex. -/
theorem simple_of_convex (conv : ArtinHull.Convex S) (base : FreeGroupoid (SupportedCubes S (X := X) (o,0))) :
    Subsingleton (End base) := by
  let root := coordinateAt base.as.as ∅ (Finset.empty_subset _)
  let B := ArtinHull.convexGrading S conv root
  let data : SquareRealization (C := SupportedCubes S (X := X) (o,0)) B := {
    vertex := vertex inside
    origin C := coordinateAt C ∅ (Finset.empty_subset _)
    anchor C := vertex_below_corner inside sy ir C ∅ (Finset.empty_subset _)
    edgeFace := signedEdge inside
    edgeFirst h := (signed_edge_ends inside sy ir h).1
    edgeLast h := (signed_edge_ends inside sy ir h).2
    reverse h := signedEdge_reverse inside h
    square xy yw xz zw distinct opposite := signed_square_roof inside sy ir xy yw xz zw distinct opposite
    corners h := face_anchors_joined inside sy ir h }
  exact simple_of_square_realization data base

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.SupportedCubes

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.SupportedCubes.simple_of_convex

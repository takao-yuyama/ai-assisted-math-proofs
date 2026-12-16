import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotStageMixedContacts
import WellNestedWordProblem.MalnormalSpecialQuotients.DartComponents

/-! A whole lifted stage is encoded by its black and peripheral
carrier components. Their geometric supports describe which
developed coordinates can occur in one lifted component. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.AttachmentForest WellNestedWordProblem.CubicalGeometry.Depth WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup
noncomputable section

variable {G L V I : Type} [GroupLaw G] [Fintype L] [Finite V]
variable {E : L → L → Prop} {X : Local E V} {o : V}
variable {D : Finset (Hyperplane X)} {t : Mask X}
variable (Z : I → Peripheral X)
variable (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
variable (e : G ≃* loops X o) (P : I → Subgroup G) (p : PeripheralFrame X o Z)
variable [∀ i,Finite (Z i).W]
variable (loops_at : ∀ i,p.basedLoops i = (P i).map (inclusion X o e))
variable (reach : ∀ i q, ∃ g,Path (Z i).Y (p i) g q)

private abbrev Live := CutLocal.live X o (D : Set (Hyperplane X)) t
private abbrev block (b : Live (D := D) (t := t) (X := X) (o := o)) :=
  CutLocal.block X o (D : Set (Hyperplane X)) b.val

def stageCarrierGraph : SimpleGraph (Live (D := D) (t := t) (X := X) (o := o) ⊕ Coset P) :=
  intersectionGraph (fun b c => meet (block b) (peripheralSupport X o e P Z p c))

def stageDartGraphIso :
    graph (classify (flatStageRed (D := D) (t := t) (o := o) Z)) ≃g
      stageCarrierGraph (D := D) (t := t) Z e P p where
  toEquiv := Equiv.sumCongr
    (Equiv.ofBijective (stageBlackLabels Z sy ir) (stage_black_labels_bijective Z sy ir))
    (Equiv.ofBijective (stageRedLabels Z sy ir e P p loops_at reach)
      (stage_red_labels_bijective Z sy ir e P p loops_at reach))
  map_rel_iff' := by
    rintro (b|c) (b'|c')
    · exact Iff.rfl
    · exact (stage_dart_iff_intersection Z sy ir e P p loops_at reach b c').symm
    · exact (stage_dart_iff_intersection Z sy ir e P p loops_at reach b' c).symm
    · exact Iff.rfl

def flatStageLabel (u : FlatStageLift (D := D) (t := t) (o := o) Z) :
    Live (D := D) (t := t) (X := X) (o := o) ⊕ Coset P :=
  (stageDartGraphIso Z sy ir e P p loops_at reach) (classify (flatStageRed Z) u)

private abbrev lab := flatStageLabel (D := D) (t := t) Z sy ir e P p loops_at reach

theorem stage_label_black (u : BlackStageLift (D := D) (t := t) (o := o) Z) :
    lab Z sy ir e P p loops_at reach u.val = .inl (stageBlackLabel Z u) := by
  unfold lab flatStageLabel
  rw [black_kind (flatStageRed Z) u.property]
  rfl

theorem stage_label_red (u : RedStageLift (D := D) (t := t) (o := o) Z) :
    lab Z sy ir e P p loops_at reach u.val =
      .inr (stageRedLabel Z e P p loops_at reach u) := by
  unfold lab flatStageLabel
  rw [red_kind (flatStageRed Z) u.property]
  rfl

theorem flat_stage_reachable_iff (u v : FlatStageLift (D := D) (t := t) (o := o) Z) :
    (stageCarrierGraph (D := D) (t := t) Z e P p).Reachable
      (lab Z sy ir e P p loops_at reach u) (lab Z sy ir e P p loops_at reach v) ↔
    Relation.EqvGen (fun x y : FlatStageLift (D := D) (t := t) (o := o) Z => x ≤ y) u v := by
  let red := flatStageRed (D := D) (t := t) (o := o) Z
  let iso := stageDartGraphIso (D := D) (t := t) Z sy ir e P p loops_at reach
  have compare := dart_graph_reachable_iff red
    (lifted_up Z (isFlatStageFace (D := D) (t := t) Z) (AugmentedFoot Z (o,0))) u v
  constructor
  · intro seen
    apply compare.mp
    change (stageCarrierGraph (D := D) (t := t) Z e P p).Reachable
      (iso (classify red u)) (iso (classify red v)) at seen
    have l : iso.symm.toHom (iso (classify red u)) = classify red u := iso.toEquiv.symm_apply_apply _
    have r : iso.symm.toHom (iso (classify red v)) = classify red v := iso.toEquiv.symm_apply_apply _
    have path := seen.map iso.symm.toHom
    rwa [l,r] at path
  · intro path
    exact (compare.mpr path).map iso.toHom

def stageLabelCarrier : Live (D := D) (t := t) (X := X) (o := o) ⊕ Coset P → Set (sites X o)
  | .inl b => block b
  | .inr c => peripheralSupport X o e P Z p c

theorem stage_origin_in_carrier (u : FlatStageLift (D := D) (t := t) (o := o) Z) :
    augmentedOrigin Z u.val ∈ stageLabelCarrier Z e P p (lab Z sy ir e P p loops_at reach u) := by
  by_cases h : flatStageRed Z u
  · let v : RedStageLift (D := D) (t := t) (o := o) Z := ⟨u,h⟩
    rw [stage_label_red Z sy ir e P p loops_at reach v]
    obtain ⟨R,shape,z,pt,read⟩ := stage_red_label_spec Z e P p loops_at reach v
    exact ⟨z,read⟩
  · let v : BlackStageLift (D := D) (t := t) (o := o) Z := ⟨u,h⟩
    rw [stage_label_black Z sy ir e P p loops_at reach v]
    have where_ : augmentedOrigin Z u.val = Cube.physicalSite o (toFlatStageBlack Z v) := Subtype.ext rfl
    change augmentedOrigin Z u.val ∈ block (stageBlackLabel Z v)
    rw [where_]
    rfl

theorem stage_coordinate_realized (b : Live (D := D) (t := t) (X := X) (o := o) ⊕ Coset P)
    (x : sites X o) (hx : x ∈ stageLabelCarrier Z e P p b) :
    ∃ u : FlatStageLift (D := D) (t := t) (o := o) Z,
      lab Z sy ir e P p loops_at reach u = b ∧ augmentedOrigin Z u.val = x := by
  cases b with
  | inl b =>
    let phase := fun j hj => CutLocal.in_phase X o (D : Set (Hyperplane X)) t b hx j hj
    let k := Cube.vertexLift (CutLocal.lifted X o x) phase
    let u := fromFlatStageBlack Z k
    have first : toFlatStageBlack Z u = k := flat_stage_black_projection_roundtrip Z k
    have read : Cube.coordinate k.val = x.val := Cube.coordinate_vertexLift _ _
    have point : Cube.physicalSite o k = x := Subtype.ext read
    have label_u : stageBlackLabel Z u = b := by
      apply Subtype.ext
      change CutLocal.label X o (D : Set (Hyperplane X)) (Cube.physicalSite o (toFlatStageBlack Z u)) = b.val
      rwa [first,point]
    exact ⟨u.val,(stage_label_black Z sy ir e P p loops_at reach u).trans (congrArg Sum.inl label_u),
      Subtype.ext ((congrArg (fun k : Cube.FlatSite (X := X) (o,0) D t => Cube.coordinate k.val) first).trans read)⟩
  | inr c =>
    obtain ⟨w,inside,_⟩ := peripheral_vertex e P Z p sy ir c x hx
    let y : RedElevation e P Z p c := ⟨w,peripheral_vertex_in_elevation e P Z p inside⟩
    let u := fromFlatStageElevation (D := D) (t := t) Z e P p c y
    have l := stage_red_label_of_elevation (D := D) (t := t) Z e P p loops_at reach c y
    obtain ⟨q,shape,coord,tag⟩ := inside
    exact ⟨u.val,(stage_label_red Z sy ir e P p loops_at reach u).trans (congrArg Sum.inr l),Subtype.ext coord⟩

theorem stage_component_coordinates (root : FlatStageLift (D := D) (t := t) (o := o) Z) (x : sites X o) :
    (∃ u : FlatStageLift (D := D) (t := t) (o := o) Z,
      Relation.EqvGen (fun u v : FlatStageLift (D := D) (t := t) (o := o) Z => u ≤ v) root u ∧
        augmentedOrigin Z u.val = x) ↔
    ∃ b, (stageCarrierGraph (D := D) (t := t) Z e P p).Reachable
      (lab Z sy ir e P p loops_at reach root) b ∧ x ∈ stageLabelCarrier Z e P p b := by
  constructor
  · rintro ⟨u,path,rfl⟩
    exact ⟨_,(flat_stage_reachable_iff Z sy ir e P p loops_at reach root u).mpr path,
      stage_origin_in_carrier Z sy ir e P p loops_at reach u⟩
  · rintro ⟨b,path,inside⟩
    obtain ⟨u,same,coord⟩ := stage_coordinate_realized Z sy ir e P p loops_at reach b x inside
    have moved := (congrArg (fun k => (stageCarrierGraph (D := D) (t := t) Z e P p).Reachable
        (lab Z sy ir e P p loops_at reach root) k) same).mpr path
    exact ⟨u,(flat_stage_reachable_iff Z sy ir e P p loops_at reach root u).mp moved,coord⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.stage_component_coordinates

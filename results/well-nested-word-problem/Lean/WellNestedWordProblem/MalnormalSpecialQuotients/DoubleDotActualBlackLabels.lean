import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotLiftedChamberPaths
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinChamberSheets

/-! The black components of the lifted flat chamber are exactly the
actual components of the cut Artin development on the given sheet.
The component labels retain their developed coordinates. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.Development
noncomputable section

variable {L V : Type} {E : L → L → Prop} {X : Local E V} [Finite L] [Finite V]
variable (o : V) {D : Finset (Hyperplane X)} {t : Mask X}
local instance instDecidableEqHyperplane_wNMSQTDoubleDotActualBlackLabels : DecidableEq (Hyperplane X) := Classical.decEq _

def physicalSite (u : FlatSite (o,0) D t) : sites X o :=
  ⟨coordinate u.val,(u.val.face.corner ∅).1,forget X (coordinate_path u.val)⟩

omit [Finite L] in
theorem physicalSite_proj (u : FlatSite (o,0) D t) :
    proj X o (physicalSite o u) = (u.val.face.corner ∅).1 := by
  apply (actionHom X (coordinate u.val)).injective
  exact (path_action X (reaches X o (physicalSite o u))).trans
    (path_action X (forget X (coordinate_path u.val))).symm

theorem physicalSite_sheet (u : FlatSite (o,0) D t) :
    CutLocal.sheet X o (physicalSite o u) = (u.val.face.corner ∅).2 := by
  have eq : (proj X o (physicalSite o u),CutLocal.sheet X o (physicalSite o u)) = u.val.face.corner ∅ :=
    (actionHom (cover X) (coordinate u.val)).injective
      ((path_action (cover X) (CutLocal.lifted X o (physicalSite o u))).trans
        (path_action (cover X) (coordinate_path u.val)).symm)
  exact congrArg Prod.snd eq

def physicalComponent (u : FlatSite (o,0) D t) : CutLocal.live X o (D : Set (Hyperplane X)) t :=
  ⟨CutLocal.label X o (D : Set (Hyperplane X)) (physicalSite o u),physicalSite o u,rfl,by
    intro j hj
    rw [physicalSite_sheet]
    change (u.val.face.sheet + bits X ∅) j = t j
    rw [bits_empty,add_zero]
    exact u.property.2 j hj⟩

variable (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)

include sy ir in
theorem physicalComponent_eq (u v : FlatSite (o,0) D t) :
    physicalComponent o u = physicalComponent o v ↔
      Relation.EqvGen (fun a b : FlatSite (o,0) D t => a ≤ b) u v := by
  refine Iff.trans ?_ (flat_component_iff_cut_path sy ir u v).symm
  constructor
  · intro eq
    have path := Quotient.exact (congrArg Subtype.val eq)
    change Path (CutLocal.cut X (D : Set (Hyperplane X))) (proj X o (physicalSite o u))
      ((coordinate u.val)⁻¹ * coordinate v.val) (proj X o (physicalSite o v)) at path
    rwa [physicalSite_proj,physicalSite_proj] at path
  · intro path
    apply Subtype.ext
    apply Quotient.sound
    change Path (CutLocal.cut X (D : Set (Hyperplane X))) (proj X o (physicalSite o u))
      ((coordinate u.val)⁻¹ * coordinate v.val) (proj X o (physicalSite o v))
    rwa [physicalSite_proj,physicalSite_proj]

theorem physicalComponent_surjective :
    Function.Surjective (physicalComponent (X := X) (D := D) (t := t) o) := by
  intro k
  obtain ⟨x,hx,phase⟩ := k.property
  let u : FlatSite (o,0) D t := vertexLift (CutLocal.lifted X o x) phase
  have same : physicalSite o u = x := Subtype.ext (coordinate_vertexLift _ _)
  refine ⟨u,Subtype.ext ?_⟩
  change CutLocal.label X o (D : Set (Hyperplane X)) (physicalSite o u) = k.val
  exact (congrArg (CutLocal.label X o (D : Set (Hyperplane X))) same).trans hx

def physicalComponents :
    Quot (fun a b : FlatSite (o,0) D t => a ≤ b) ≃ CutLocal.live X o (D : Set (Hyperplane X)) t := by
  let labels : Quot (fun a b : FlatSite (o,0) D t => a ≤ b) → _ :=
    Quot.lift (physicalComponent o) (fun _ _ h =>
      (physicalComponent_eq o sy ir _ _).mpr (Relation.EqvGen.rel _ _ h))
  apply Equiv.ofBijective labels
  constructor
  · intro u v
    induction u using Quot.ind with
    | _ u =>
      induction v using Quot.ind with
      | _ v =>
        intro same
        exact Quot.eqvGen_sound ((physicalComponent_eq o sy ir _ _).mp same)
  · intro k
    obtain ⟨u,e⟩ := physicalComponent_surjective o k
    exact ⟨Quot.mk _ u,e⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube.physicalComponents

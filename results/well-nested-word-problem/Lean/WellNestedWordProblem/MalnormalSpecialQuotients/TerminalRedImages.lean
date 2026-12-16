import WellNestedWordProblem.MalnormalSpecialQuotients.TerminalRedPaths
import WellNestedWordProblem.MalnormalSpecialQuotients.AmbientRedStabilizers
import WellNestedWordProblem.MalnormalSpecialQuotients.ActualCommonRedSlice

/-! A reached red component contributes exactly one peripheral
stabilizer to the terminal attachment description, up to its based route. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.Frames

open CategoryTheory

variable {C D : Type} [Groupoid.{0} C] [Groupoid.{0} D] (F : C ⥤ D)
variable {o : D} {x y : C}

theorem based_range_along (s : o ⟶ F.obj x) (q : x ⟶ y) :
    (basedFunctorMap F (s ≫ F.map q)).range = (basedFunctorMap F s).range := by
  have read (p : End y) : basedFunctorMap F (s ≫ F.map q) p =
      basedFunctorMap F s (changeBase q p) := by
    change (s ≫ F.map q) ≫ F.map p ≫ Groupoid.inv (s ≫ F.map q) =
      s ≫ F.map (q ≫ p ≫ Groupoid.inv q) ≫ Groupoid.inv s
    simp only [Groupoid.inv_eq_inv,Functor.map_comp,Functor.map_inv,IsIso.inv_comp,Category.assoc]
  ext h
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨changeBase q p,(read p).symm⟩
  · rintro ⟨p,rfl⟩
    refine ⟨changeBase (Groupoid.inv q) p,(read _).trans ?_⟩
    apply congrArg (basedFunctorMap F s)
    change q ≫ (Groupoid.inv q ≫ p ≫ Groupoid.inv (Groupoid.inv q)) ≫ Groupoid.inv q = p
    simp only [Groupoid.inv_eq_inv,IsIso.inv_inv,Category.assoc,IsIso.hom_inv_id_assoc,
      IsIso.hom_inv_id,Category.comp_id]

theorem based_range_conjugate (s t : o ⟶ F.obj x) :
    let a : End o := s ≫ Groupoid.inv t
    (basedFunctorMap F t).range = (basedFunctorMap F s).range.map
      (MulAut.conj a).toMonoidHom := by
  let a : End o := s ≫ Groupoid.inv t
  change (basedFunctorMap F t).range = (basedFunctorMap F s).range.map (MulAut.conj a).toMonoidHom
  have identify (p : End x) : basedFunctorMap F t p = (MulAut.conj a) (basedFunctorMap F s p) := by
    change t ≫ F.map p ≫ Groupoid.inv t =
      Groupoid.inv a ≫ (s ≫ F.map p ≫ Groupoid.inv s) ≫ a
    simp only [a,Groupoid.inv_eq_inv,IsIso.inv_comp,IsIso.inv_inv,Category.assoc,IsIso.inv_hom_id_assoc]
  ext h
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨basedFunctorMap F s p,⟨p,rfl⟩,(identify p).symm⟩
  · rintro ⟨_,⟨p,rfl⟩,eq⟩
    exact ⟨p,(identify p).trans eq⟩

end WellNestedWordProblem.MalnormalSpecialQuotients.Frames

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.TerminalGraph
noncomputable section

variable {L V I : Type} [Finite L] [Finite V]
variable {E : L → L → Prop} {X : Local E V} (Z : I → Peripheral X)
variable {t : Mask X} {o : V} {i : I}
local instance instFintypeHyperplane_wNMSQTTerminalRedImages : Fintype (Hyperplane X) := Fintype.ofFinite _

variable (r : FreeGroupoid (Stage Z Finset.univ t))

theorem terminal_red_slice_range (u : Slice (peripheralSide Z i) r) :
    ∃ (j : Index (DoubleDot.Red Z)) (g : End r),
      (basedInclusion (peripheralSide Z i) r u).range =
        (terminalLocalAt Z r j).range.map (MulAut.conj g).toMonoidHom := by
  obtain ⟨A,shape⟩ := u.property
  let face : DoubleDot.Red Z := ⟨i,A⟩
  let x := FreeGroupoid.mk face
  let F := redToStage (D := Finset.univ) (t := t) Z
  have same : u.val.face = redCellOfStage Z x.as.as := Subtype.ext shape
  let q : r ⟶ F.obj x := u.val.route ≫ eqToHom (congrArg FreeGroupoid.mk same)
  have slice_eq : redStageSlice Z x r q = u := Subtype.ext (site_with_face_equality u.val same)
  have range_eq := (red_to_stage_based_range Z x r q).symm
  rw [slice_eq] at range_eq
  let j := Frames.component x
  let p := Frames.path x
  let k := q ≫ Groupoid.inv (F.map p)
  obtain ⟨s,read⟩ := terminal_local_seen Z r j ⟨k⟩
  let a : End r := s ≫ Groupoid.inv k
  refine ⟨j,a,?_⟩
  have back : k ≫ F.map p = q := by
    change (q ≫ Groupoid.inv (F.map p)) ≫ F.map p = q
    exact (Category.assoc ..).trans ((congrArg (q ≫ ·) (Groupoid.inv_comp _)).trans (Category.comp_id q))
  have at_k : (Frames.basedFunctorMap F q).range = (Frames.basedFunctorMap F k).range :=
    (congrArg (fun a : r ⟶ F.obj x => (Frames.basedFunctorMap F a).range) back).symm.trans
      (Frames.based_range_along F k p)
  have written := congrArg (fun f : LocalGroup j →* End r =>
    f.range.map (MulAut.conj a).toMonoidHom) read.symm
  exact range_eq.trans (at_k.trans ((Frames.based_range_conjugate F s k).trans written))

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.CubicalGeometry.Depth
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup

variable {G : Type} [GroupLaw G] [Fintype L]
variable (e : G ≃* loops X o) (P : I → Subgroup G) (p : PeripheralFrame X o Z)
variable [∀ i, Finite (Z i).W]
variable (sy : ∀ a b, E a b → E b a) (ir : ∀ a, ¬E a a)
variable (loops_at : ∀ i,p.basedLoops i = (P i).map (inclusion X o e))
variable (reach : ∀ i q, ∃ g,Path (Z i).Y (p i) g q)
variable (start : AugmentedFoot Z (X := X) (o,0) ⟶ (stageAmbientFunctor Z).obj r)

include sy ir loops_at reach in
theorem terminal_local_is_peripheral (j : Index (DoubleDot.Red Z))
    (seen : Frames.Seen r ((redToStage Z).obj (Frames.origin j))) :
    letI := Cube.redLabelAction o e P
    ∃ c : Coset P, ((stageDeckHom Z r start).comp (terminalLocalAt Z r j)).range =
      MulAction.stabilizer (End (Cube.Foot (X := X) (o,0))) c := by
  let _ := Cube.redLabelAction o e P
  obtain ⟨q,read⟩ := terminal_local_seen Z r j seen
  let x := Frames.origin j
  let i := x.as.as.1
  let u := redStageSlice Z x r q
  let v := redStageAmbientLift Z i r start u
  have shape : v.val.face = originalRed Z i x.as.as.2 := rfl
  obtain ⟨c,marked,_⟩ := red_elevation_unique e P Z p loops_at i x.as.as.2 v.val shape (reach i _)
  let w : RedElevation e P Z p c := ⟨v.val,marked⟩
  obtain ⟨A,match_,_⟩ := marked
  have labels : c.label = i := congrArg Sigma.fst (Sum.inr.inj (congrArg Subtype.val (match_.symm.trans shape)))
  have auxiliary (b : I) (eq : c.label = b) (s : Slice (peripheralSide Z b) (AugmentedFoot Z (X := X) (o,0)))
      (read : s.val = w.val) :
      ((basedInclusion (peripheralSide Z b) (AugmentedFoot Z (o,0)) s).range).map
        (projectedDeckEquiv Z).toMonoidHom = MulAction.stabilizer (End (Cube.Foot (X := X) (o,0))) c := by
    subst b
    rw [show s = redRoutedSlice Z e P p c w from Subtype.ext read]
    exact red_elevation_stabilizer_eq Z e P p sy ir loops_at reach c w
  refine ⟨c,?_⟩
  rw [MonoidHom.range_comp,read,red_to_stage_based_range,red_stage_range_projects]
  exact auxiliary i labels v rfl

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.terminal_red_slice_range
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.terminal_local_is_peripheral

import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotWallSteps

/-! A black component along the next cutting hyperplane is
determined precisely by its cut component and its physical link
coset. The converse lifts a link path one signed edge at a time. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
noncomputable section

variable {L V : Type} {E : L → L → Prop} {X : Local E V}
local instance instDecidableEqHyperplane_wNMSQTDoubleDotWallComponents : DecidableEq (Hyperplane X) := Classical.decEq _
variable {o : V} {D : Finset (Hyperplane X)} {t : Mask X} {a : Hyperplane X}
variable [Finite L] [Finite V]
variable (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)

omit [Finite L] [Finite V] in
private theorem axis_same_endpoints {b : L} {p q v w : Sheets X}
    (source : p = v) (target : q = w)
    (e : (cover X).edge b p q) (f : (cover X).edge b v w) : axisOf e = axisOf f := by
  subst v
  subst w
  rfl

omit [Finite L] [Finite V] in
private theorem line_same_origin {b : L} {p q v w : Sheets X} (source : p = v)
    (e : (cover X).edge b p q) (f : (cover X).edge b v w) : line e = line f := by
  subst v
  have eq := ((cover X).injective_edges b).next e f
  subst w
  rfl

include sy ir in
theorem wall_connected_of_same_origin (u v : WallSite (D := D) (t := t) o a)
    (point : wallOrigin u = wallOrigin v) (coord : coordinate u.val.val = coordinate v.val.val) :
    WallConnected u v := by
  obtain ⟨up,eu,_,lower_u,face_u,coord_u,sub_u⟩ := lower_wall_line sy ir u
  obtain ⟨vp,ev,_,lower_v,face_v,coord_v,sub_v⟩ := lower_wall_line sy ir v
  have eq : lower_u = lower_v := Subtype.ext (Subtype.ext (lift_eq_of_face_coordinate sy ir
    (face_u.trans ((line_same_origin point eu ev).trans face_v.symm))
    (coord_u.trans (coord.trans coord_v.symm))))
  rw [←eq] at sub_v
  exact .trans _ _ _ (.symm _ _ (.rel _ _ sub_u)) (.rel _ _ sub_v)

include sy ir in
theorem follows_wall_link_path (u : WallSite (D := D) (t := t) o a)
    {x y : V} {g : Artin (LabelRestriction.graph E (ArtinWords.link E (color X a)))}
    (p : Path (LabelRestriction.sublocal (ArtinWords.link E (color X a))
      (CutLocal.cut X (D : Set (Hyperplane X)))) x g y)
    (at_x : (wallOrigin u).1 = x) :
    ∃ v : WallSite (D := D) (t := t) o a, (wallOrigin v).1 = y ∧
      coordinate v.val.val = coordinate u.val.val * LabelRestriction.inclusion E (ArtinWords.link E (color X a)) g ∧
      WallConnected u v := by
  let φ := LabelRestriction.inclusion E (ArtinWords.link E (color X a))
  induction p with
  | nil => exact ⟨u,at_x,by rw [map_one,mul_one],.refl _⟩
  | @plus v y g b _ step ih =>
    obtain ⟨mid,at_mid,coord_mid,reaches⟩ := ih
    obtain ⟨e,no⟩ := step
    let s := (wallOrigin mid).2
    let w := s+unit X (wall X b.val e)
    let raw : (cover X).edge b.val (v,s) (y,w) := ⟨e,rfl⟩
    have source_eq : (v,s) = wallOrigin mid := Prod.ext at_mid.symm rfl
    let edge : (cover X).edge b.val (wallOrigin mid) (y,w) := source_eq ▸ raw
    have miss : axisOf edge ∉ D := by
      intro h
      apply no
      change axisOf raw ∈ D
      rwa [axis_same_endpoints source_eq rfl raw edge]
    obtain ⟨last,at_last,read_last,joined⟩ :=
      wall_positive_step sy ir mid edge miss (b.property.elim id (sy _ _))
    refine ⟨last,congrArg Prod.fst at_last,?_,.trans _ _ _ reaches joined⟩
    change coordinate last.val.val = coordinate u.val.val * φ (g*gen _ b)
    rw [read_last,coord_mid,map_mul,LabelRestriction.inclusion_gen,mul_assoc]
  | @minus v y g b _ step ih =>
    obtain ⟨mid,at_mid,coord_mid,reaches⟩ := ih
    obtain ⟨e,no⟩ := step
    let s := (wallOrigin mid).2
    let w := s+unit X (wall X b.val e)
    let raw : (cover X).edge b.val (y,w) (v,s) :=
      ⟨e,(toggle_inverse X (h := wall X b.val e)).mp rfl⟩
    have into : (v,s) = wallOrigin mid := Prod.ext at_mid.symm rfl
    let edge : (cover X).edge b.val (y,w) (wallOrigin mid) := into ▸ raw
    have miss : axisOf edge ∉ D := by
      intro h
      apply no
      change axisOf raw ∈ D
      rwa [axis_same_endpoints rfl into raw edge]
    obtain ⟨last,at_last,read_last,joined⟩ :=
      wall_negative_step sy ir mid edge miss (b.property.elim id (sy _ _))
    refine ⟨last,congrArg Prod.fst at_last,?_,.trans _ _ _ reaches joined⟩
    change coordinate last.val.val = coordinate u.val.val * φ (g*(gen _ b)⁻¹)
    rw [read_last,coord_mid,map_mul,map_inv,LabelRestriction.inclusion_gen,mul_assoc]

include sy ir in
/-- The two labels of an actual lifted black wall component identify
that component completely. -/
theorem wall_component_iff_labels (u v : WallSite (D := D) (t := t) o a) :
    WallConnected u v ↔
      physicalComponent o u.val = physicalComponent o v.val ∧ wallPosition o a u = wallPosition o a v := by
  constructor
  · intro h
    induction h with
    | rel u v edge =>
      exact ⟨(physicalComponent_eq o sy ir _ _).mpr (.rel _ _ edge),
        wallPosition_of_face o sy ir edge⟩
    | refl _ => exact ⟨rfl,rfl⟩
    | symm _ _ _ ih => exact ⟨ih.1.symm,ih.2.symm⟩
    | trans _ _ _ _ _ ih jh => exact ⟨ih.1.trans jh.1,ih.2.trans jh.2⟩
  · rintro ⟨cut_,wall_⟩
    obtain ⟨g,read,path⟩ := wall_path_in_link o sy ir u v cut_ wall_
    obtain ⟨w,_,coord,seen⟩ := follows_wall_link_path sy ir u path rfl
    have coord' : coordinate w.val.val = coordinate v.val.val := by rw [coord,read,mul_inv_cancel_left]
    have point : wallOrigin w = wallOrigin v :=
      (actionHom (cover X) (coordinate v.val.val)).injective
        ((path_action (cover X) (coord' ▸ coordinate_path w.val.val)).trans
          (path_action (cover X) (coordinate_path v.val.val)).symm)
    exact .trans _ _ _ seen (wall_connected_of_same_origin sy ir w v point coord')

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube.wall_component_iff_labels

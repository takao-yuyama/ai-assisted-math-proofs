import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotMixedWallIncidences
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotAdjacentMixedFaces

/-! The mixed face incidences between any two fixed carrier labels
form a connected part of the lifted augmented face order. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.MixedWallIncidence

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.CubicalGeometry.Depth
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup
noncomputable section

variable {G L V I : Type} [GroupLaw G] [Fintype L] [Finite V]
variable {E : L → L → Prop} {X : Local E V} {o : V}
variable {D : Finset (Hyperplane X)} {t : Mask X} {a : Hyperplane X}
variable {e : G ≃* loops X o} {P : I → Subgroup G} {Z : I → Peripheral X} {p : PeripheralFrame X o Z}
variable [∀ i,Finite (Z i).W]
variable {b : Cube.EdgeCarrierLabel (D := D) (t := t) o a} {c : Coset P}

/-- A positive unit step in the contact set connects the two
normalized incidences through a single common mixed square. -/
theorem normalized_positive_join (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
    (f g : MixedWallIncidence e P Z p b c) (hf : f.Normalized) (hg : g.Normalized)
    (k : L) (near : g.origin.val = f.origin.val*gen E k) :
    Relation.EqvGen below f g := by
  obtain ⟨S,R,z,w,z_face,w_face,z_proj,_,tag,first,second,red₁,red₂,mixed⟩ :=
    adjacent_mixed_wall_faces e P Z p sy ir b c f.origin g.origin
      (origin_in_contact sy ir f) (origin_in_contact sy ir g) k near f.wall g.wall
      hf.1 hg.1 rfl rfl f.wall_label f.peripheral g.peripheral f.upper g.upper
      f.upper_face g.upper_face hf.2 hg.2 f.redLabel g.redLabel
  have same := (Cube.wall_component_iff_labels sy ir f.wall S).mp (Relation.EqvGen.rel _ _ first)
  have label : Cube.edgeLabel o a S = b := (Subtype.ext (Prod.ext same.1 same.2)).symm.trans f.wall_label
  let upper : MixedWallIncidence e P Z p b c := ⟨S,R,z,w,z_face,w_face,z_proj,label,tag,mixed⟩
  have less₁ : f.below upper := ⟨lower_le_of_wall_le sy ir f upper first,red₁⟩
  have less₂ : g.below upper := ⟨lower_le_of_wall_le sy ir g upper second,red₂⟩
  exact .trans _ _ _ (.rel _ _ less₁) (.symm _ _ (.rel _ _ less₂))

/-- Every pair of actual mixed incidences between the same carrier
labels is joined by an incidence path. -/
theorem connected_between_labels (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
    (f g : MixedWallIncidence e P Z p b c) :
    Relation.EqvGen below f g := by
  classical
  obtain ⟨f',f_norm,f_less,_⟩ := normalized_below sy ir f
  obtain ⟨g',g_norm,g_less,_⟩ := normalized_below sy ir g
  let S := Cube.contactOrigins o a e P Z p b c
  let toSite (x : S) : sites X o := x.property.1.choose
  have toSite_value (x : S) : (toSite x).val = x.val := x.property.1.choose_spec.2
  have hit (x : S) : (toSite x).val ∈ S := (toSite_value x).symm ▸ x.property
  have lifts (x : S) : ∃ j : MixedWallIncidence e P Z p b c, j.Normalized ∧ j.origin = toSite x :=
    normalized_at_origin sy ir (toSite x) (hit x)
  let pick (x : S) := (lifts x).choose
  have normal (x : S) : (pick x).Normalized := (lifts x).choose_spec.1
  have value (x : S) : (pick x).origin.val = x.val :=
    (congrArg (fun z : sites X o => z.val) (lifts x).choose_spec.2).trans (toSite_value x)
  let T := ArtinHull.local_ S (Cube.contact_origins_convex o a e P Z p b c) ir
  have path {x y : S} {read : Artin E} (p : Path T x read y) :
      Relation.EqvGen below (pick x) (pick y) := by
    induction p with
    | nil => exact .refl _
    | @plus mid dst _ k _ step ih =>
      have hop : (pick dst).origin.val = (pick mid).origin.val*gen E k := by
        rw [value,value]
        exact step
      exact .trans _ _ _ ih (normalized_positive_join sy ir (pick mid) (pick dst) (normal _) (normal _) k hop)
    | @minus mid dst _ k _ step ih =>
      have hop : (pick mid).origin.val = (pick dst).origin.val*gen E k := by
        rw [value,value]
        exact step
      exact .trans _ _ _ ih (.symm _ _
        (normalized_positive_join sy ir (pick dst) (pick mid) (normal _) (normal _) k hop))
  let x : S := ⟨f'.origin.val,origin_in_contact sy ir f'⟩
  let y : S := ⟨g'.origin.val,origin_in_contact sy ir g'⟩
  obtain ⟨_,route⟩ := ArtinHull.connected S (Cube.contact_origins_convex o a e P Z p b c) ir x y
  have first : Relation.EqvGen below f (pick x) := .trans _ _ _ (.symm _ _ (.rel _ _ f_less))
    (.rel _ _ (normalized_same_origin sy ir f' (pick x) f_norm (normal x) (Subtype.ext (value x).symm)))
  have last : Relation.EqvGen below (pick y) g := .trans _ _ _
    (.rel _ _ (normalized_same_origin sy ir (pick y) g' (normal y) g_norm (Subtype.ext (value y))))
    (.rel _ _ g_less)
  exact .trans _ _ _ first (.trans _ _ _ (path route) last)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.MixedWallIncidence

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.MixedWallIncidence.connected_between_labels

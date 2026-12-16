import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotMixedContactRecognition
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotRedCubeUniqueness

/-! Mixed incidences in one specified black and red component.
Each contains a normalized incidence at a wall vertex. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.CubicalGeometry.Depth
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup
noncomputable section

variable {G L V I : Type} [GroupLaw G] [Fintype L] [Finite V]
variable {E : L → L → Prop} {X : Local E V} {o : V}
variable {D : Finset (Hyperplane X)} {t : Mask X} {a : Hyperplane X}
variable (e : G ≃* loops X o) (P : I → Subgroup G) (Z : I → Peripheral X) (p : PeripheralFrame X o Z)
variable [∀ i,Finite (Z i).W]
local instance instDecidableEqHyperplane_wNMSQTDoubleDotMixedWallIncidences : DecidableEq (Hyperplane X) := Classical.decEq _

/-- The actual lifted face incidence with its black and red labels. -/
structure MixedWallIncidence (b : Cube.EdgeCarrierLabel (D := D) (t := t) o a) (c : Coset P) where
  wall : Cube.WallSite (D := D) (t := t) o a
  peripheral : RedCube (Z c.label)
  lower : AugmentedSite Z (o,0)
  upper : AugmentedSite Z (o,0)
  lower_face : lower.face = original (t := 0) Z wall.val.val.face
  upper_face : upper.face = originalRed Z c.label peripheral
  lower_projection : blackProjection Z (o,0) lower = wall.val.val
  wall_label : Cube.edgeLabel o a wall = b
  redLabel : Cube.AtPeripheralOrigin e P Z p c peripheral (siteCoordinate Z (o,0) upper)
  attaches : lower ≤ upper

variable {e P Z p}
variable {b : Cube.EdgeCarrierLabel (D := D) (t := t) o a} {c : Coset P}

namespace MixedWallIncidence

/-- Both cells of a normalized incidence project to the same
one-dimensional wall face. -/
def Normalized (d : MixedWallIncidence e P Z p b c) : Prop :=
  Cube.WallVertex d.wall ∧ blackProjection Z (o,0) d.upper = d.wall.val.val

def below (d f : MixedWallIncidence e P Z p b c) : Prop :=
  d.lower ≤ f.lower ∧ d.upper ≤ f.upper

def origin (d : MixedWallIncidence e P Z p b c) : sites X o :=
  Cube.physicalSite o d.wall.val

/-- The origin of each actual mixed incidence lies in the convex
contact set of its two labels. -/
theorem origin_in_contact (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
    (f : MixedWallIncidence e P Z p b c) :
    f.origin.val ∈ Cube.contactOrigins o a e P Z p b c := by
  have origin := mixed_origin_in_contact e P Z p sy ir f.lower f.upper f.wall c f.peripheral
    f.lower_face f.upper_face f.lower_projection f.attaches f.redLabel
  exact (congrArg (fun lab => f.origin.val ∈ Cube.contactOrigins o a e P Z p lab c) f.wall_label).mp origin

omit [∀ i,Finite (Z i).W] in
/-- The lower black faces are comparable whenever their wall
projections are comparable. -/
theorem lower_le_of_wall_le (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
    (f g : MixedWallIncidence e P Z p b c) (h : f.wall ≤ g.wall) : f.lower ≤ g.lower := by
  apply augmented_le_of_projected_le Z (o,0) sy ir
  · rw [f.lower_face,g.lower_face]
    exact Cell.Face.black (show f.wall.val.val ≤ g.wall.val.val from h).choose
  · rw [f.lower_projection,g.lower_projection]
    exact h

/-- Each incidence contains a normalized incidence at its own
developed origin, with the same two labels. -/
theorem normalized_below (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
    (f : MixedWallIncidence e P Z p b c) :
    ∃ d : MixedWallIncidence e P Z p b c, d.Normalized ∧ d.below f ∧ d.origin = f.origin := by
  obtain ⟨x,S,u,v,vertex,contained,_,coordinate,u_face,v_face,u_shadow,v_shadow,h,lo,hi⟩ :=
    mixed_incidence_reduces Z sy ir f.wall c.label f.peripheral f.lower f.upper
      f.lower_face f.upper_face f.lower_projection f.attaches
  have same := (Cube.wall_component_iff_labels sy ir x f.wall).mp (Relation.EqvGen.rel _ _ contained)
  have label : Cube.edgeLabel o a x = b := (Subtype.ext (Prod.ext same.1 same.2)).trans f.wall_label
  have red := (red_elevation_of_le e P Z p sy ir c v f.upper v_face f.upper_face hi).mpr f.redLabel
  let d : MixedWallIncidence e P Z p b c := ⟨x,S,u,v,u_face,v_face,u_shadow,label,red,h⟩
  exact ⟨d,⟨vertex,v_shadow⟩,⟨lo,hi⟩,Subtype.ext coordinate⟩

omit [∀ i,Finite (Z i).W] in
/-- Two normalized incidences with the same two labels and
coordinate have the same lifted lower and upper cells. -/
theorem normalized_same_origin (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
    (f g : MixedWallIncidence e P Z p b c) (hf : f.Normalized) (hg : g.Normalized)
    (same : f.origin = g.origin) : f.below g := by
  have coord := congrArg (fun x : sites X o => x.val) same
  have wall_eq : f.wall = g.wall := Cube.wall_vertices_eq sy ir hf.1 hg.1 coord
  have lower_face : f.lower.face = g.lower.face := f.lower_face.trans
    ((congrArg (fun w : Cube.WallSite (D := D) (t := t) o a => original (t := 0) Z w.val.val.face)
      wall_eq).trans g.lower_face.symm)
  have projection : blackProjection Z (o,0) f.lower = blackProjection Z (o,0) g.lower :=
    f.lower_projection.trans ((congrArg (fun w : Cube.WallSite (D := D) (t := t) o a => w.val.val)
      wall_eq).trans g.lower_projection.symm)
  have lower_eq := augmented_site_eq_of_face_coordinate Z (o,0) sy ir lower_face (congrArg Cube.coordinate projection)
  have upper_eq := red_site_eq_of_elevation e P Z p sy ir c f.peripheral g.peripheral f.upper g.upper
    f.upper_face g.upper_face (hf.2.trans ((congrArg
      (fun w : Cube.WallSite (D := D) (t := t) o a => w.val.val) wall_eq).trans hg.2.symm)) f.redLabel g.redLabel
  exact ⟨le_of_eq lower_eq,le_of_eq upper_eq⟩

/-- Every developed transverse contact admits a normalized mixed
incidence at exactly that origin. -/
theorem normalized_at_origin
    (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
    (x : sites X o) (inside : x.val ∈ Cube.contactOrigins o a e P Z p b c) :
    ∃ f : MixedWallIncidence e P Z p b c, f.Normalized ∧ f.origin = x := by
  obtain ⟨⟨x',found,first⟩,⟨x'',red,other⟩,⟨y,finish,second⟩⟩ := inside
  have black : x ∈ Cube.edgeCarrier o a b := (Subtype.ext first : x' = x) ▸ found
  have start : x ∈ peripheralSupport X o e P Z p c := (Subtype.ext other : x'' = x) ▸ red
  let ref := b.property.choose
  have label : Cube.edgeLabel o a ref = b := Subtype.ext b.property.choose_spec
  have here : x ∈ Cube.wallCarrier o ref := by
    change x ∈ Cube.edgeCarrier o a (Cube.edgeLabel o a ref)
    rwa [label]
  have endpoint : y = Cube.oppositeVertex ref x here := Subtype.ext second
  obtain ⟨R,q,edge,base,axis,tag⟩ :=
    Cube.red_cube_from_wall_edge e P Z p ref x here c start (endpoint ▸ finish)
  obtain ⟨w,at_label,face,coord⟩ := Cube.wall_site_for_edge b black edge axis
  obtain ⟨u,v,u_face,v_face,u_proj,v_proj,inc⟩ :=
    mixed_incidence_at Z (o,0) sy ir w.val.val c.label R (face.trans base.symm)
  have read : siteCoordinate Z (o,0) v = x.val := by
    change Cube.coordinate (blackProjection Z (o,0) v) = x.val
    rw [v_proj,coord]
  let f : MixedWallIncidence e P Z p b c :=
    ⟨w,R,u,v,u_face,v_face,u_proj,at_label,read.symm ▸ tag,inc⟩
  exact ⟨f,⟨⟨_,q,edge,face⟩,v_proj⟩,Subtype.ext coord⟩

end MixedWallIncidence
end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.MixedWallIncidence.normalized_below
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.MixedWallIncidence.normalized_at_origin

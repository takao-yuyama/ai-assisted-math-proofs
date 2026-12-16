import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotContactSquareProjection
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotRedWallLifting
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotWallVertexSquares

/-! Consecutive transverse contacts in one black-red carrier pair
have a common mixed face incidence in the lifted augmented cut. -/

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
local instance instDecidableEqHyperplane_wNMSQTDoubleDotAdjacentMixedFaces : DecidableEq (Hyperplane X) := Classical.decEq _

/-- The two lifted mixed 1-cell incidences at adjacent origins
in one contact region lie below the same mixed square incidence. -/
theorem adjacent_mixed_wall_faces (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
    (b : Cube.EdgeCarrierLabel (D := D) (t := t) o a) (c : Coset P)
    (x y : sites X o) (hx : x.val ∈ Cube.contactOrigins o a e P Z p b c)
    (hy : y.val ∈ Cube.contactOrigins o a e P Z p b c)
    (k : L) (near : y.val = x.val*gen E k)
    (u v : Cube.WallSite (D := D) (t := t) o a)
    (is_u : Cube.WallVertex u) (is_v : Cube.WallVertex v)
    (at_u : Cube.coordinate u.val.val = x.val) (at_v : Cube.coordinate v.val.val = y.val)
    (lab : Cube.edgeLabel o a u = b)
    (A B : RedCube (Z c.label)) (r s : AugmentedSite Z (o,0))
    (shape_r : r.face = originalRed Z c.label A) (shape_s : s.face = originalRed Z c.label B)
    (proj_r : blackProjection Z (o,0) r = u.val.val) (proj_s : blackProjection Z (o,0) s = v.val.val)
    (tag_r : Cube.AtPeripheralOrigin e P Z p c A (siteCoordinate Z (o,0) r))
    (tag_s : Cube.AtPeripheralOrigin e P Z p c B (siteCoordinate Z (o,0) s)) :
    ∃ S : Cube.WallSite (D := D) (t := t) o a, ∃ R : RedCube (Z c.label),
      ∃ z w : AugmentedSite Z (o,0),
        z.face = original (t := 0) Z S.val.val.face ∧ w.face = originalRed Z c.label R ∧
        blackProjection Z (o,0) z = S.val.val ∧ blackProjection Z (o,0) w = S.val.val ∧
        Cube.AtPeripheralOrigin e P Z p c R (siteCoordinate Z (o,0) w) ∧
        u ≤ S ∧ v ≤ S ∧ r ≤ w ∧ s ≤ w ∧ z ≤ w := by
  have x_base : x ∈ Cube.edgeCarrier o a b := by
    obtain ⟨x',inside,coord⟩ := hx.1
    exact (Subtype.ext coord : x' = x) ▸ inside
  have y_base : y ∈ Cube.edgeCarrier o a b := by
    obtain ⟨y',inside,coord⟩ := hy.1
    exact (Subtype.ext coord : y' = y) ▸ inside
  have x_origin : x ∈ Cube.wallCarrier o u := by
    change x ∈ Cube.edgeCarrier o a (Cube.edgeLabel o a u)
    rwa [lab]
  obtain ⟨_,transverse,axis⟩ := Cube.edge_of_wall_position o u x x_origin.2
  obtain ⟨move,S,first,second,axes,pos⟩ :=
    Cube.wall_vertices_positive_square sy ir b x y x_base y_base k near u v is_u is_v at_u at_v
  obtain ⟨_,_,link_⟩ := Cube.wall_origin_positive_edge b x y x_base y_base k near
  have comm : E (color X a) k := link_.elim id (sy _ _)
  have back := sy _ _ comm
  have apart : color X a ≠ k := fun eq => ir k (eq ▸ comm)
  obtain ⟨R,base,tag⟩ := Cube.red_contact_square_above o e P Z p b c x y hx hy k near
    comm back apart S.val.val.face transverse axis move.choose axes (Cube.wall_origin_eq_development S x pos)
  obtain ⟨z,w,z_face,w_face,z_proj,w_proj,attached⟩ :=
    mixed_incidence_at Z (o,0) sy ir S.val.val c.label R base.symm
  have coord : siteCoordinate Z (o,0) w = x.val := by
    change Cube.coordinate (blackProjection Z (o,0) w) = x.val
    rw [w_proj,pos]
  have red_tag : Cube.AtPeripheralOrigin e P Z p c R (siteCoordinate Z (o,0) w) := coord.symm ▸ tag
  have first_proj : blackProjection Z (o,0) r ≤ blackProjection Z (o,0) w := by
    rw [proj_r,w_proj]
    exact first
  have second_proj : blackProjection Z (o,0) s ≤ blackProjection Z (o,0) w := by
    rw [proj_s,w_proj]
    exact second
  refine ⟨S,R,z,w,z_face,w_face,z_proj,w_proj,red_tag,first,second,?_,?_,attached⟩
  · exact red_site_le_above_wall_vertex e P Z p sy ir c A R r w shape_r w_face tag_r red_tag u is_u proj_r first_proj
  · exact red_site_le_above_wall_vertex e P Z p sy ir c B R s w shape_s w_face tag_s red_tag v is_v proj_s second_proj

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.adjacent_mixed_wall_faces

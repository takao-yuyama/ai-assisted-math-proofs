import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotRedVertices
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotRedSquares
import WellNestedWordProblem.MalnormalSpecialQuotients.LocalPathUniqueness

/-! A unit step in a developed peripheral elevation is tracked
by the two lifted red vertex incidences of an actual red edge. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.CubicalGeometry.Depth WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup
noncomputable section

variable {G L V I : Type} [GroupLaw G] [Fintype L] [Finite V]
variable {E : L → L → Prop} {X : Local E V} {o : V}
variable (e : G ≃* loops X o) (P : I → Subgroup G) (Z : I → Peripheral X) (p : PeripheralFrame X o Z)
variable [∀ i,Finite (Z i).W]
local instance instDecidableEqHyperplane_wNMSQTDoubleDotRedVertexEdges : DecidableEq (Hyperplane X) := Classical.decEq _

omit [Fintype L] [Finite V] [∀ i,Finite (Z i).W] in
theorem projected_red_read {f g : Stage Z ∅ 0} {i : I} {U R : RedCube (Z i)}
    (f_eq : f = originalRed Z i U) (g_eq : g = originalRed Z i R)
    (h : f ≤ g) (sub : RedCube.Face U R) :
    Cube.word (Cube.incidence (project_monotone Z h)) = Cube.word (Cube.incidence sub.base) := by
  subst f
  subst g
  rfl

/-- An edge in one red elevation gives a common lifted red 1-cell
above the canonical red vertices at its two endpoints. -/
theorem peripheral_vertex_edge (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
    (c : Coset P) (x y : sites X o) (k : L)
    (read : y.val = x.val * gen E k) (u v : AugmentedSite Z (o,0))
    (left : IsPeripheralVertex e P Z p c x u) (right : IsPeripheralVertex e P Z p c y v) :
    ∃ R : RedCube (Z c.label), ∃ w : AugmentedSite Z (o,0),
      w.face = originalRed Z c.label R ∧ Cube.AtPeripheralOrigin e P Z p c R x.val ∧
        siteCoordinate Z (o,0) w = x.val ∧ u ≤ w ∧ v ≤ w := by
  obtain ⟨q,shape_u,coord_u,r,point_r,red_r⟩ := left
  obtain ⟨q',shape_v,coord_v,s,point_s,red_s⟩ := right
  let Y := (Z c.label).Y
  let root := p c.label
  let g := peripheralStart X o e p c
  have coords : s.val = r.val*gen E k := by
    apply mul_left_cancel (a := g)
    rw [red_s,←mul_assoc,red_r,read]
  have edge : Y.edge k q q' := by
    have raw := projects_edge Y root k r s coords
    change proj Y root r = q at point_r
    change proj Y root s = q' at point_s
    rwa [point_r,point_s] at raw
  let s₀ := CutLocal.sheet X o x
  let R := RedCube.single (Z c.label) k edge s₀
  let h := wall X k ((Z c.label).map_edge k edge)
  have front : (Z c.label).vertex q = proj X o x :=
    (congrArg (Z c.label).vertex point_r).symm.trans (Cube.peripheral_support_project e P Z p c x r red_r)
  have back : (Z c.label).vertex q' = proj X o y :=
    (congrArg (Z c.label).vertex point_s).symm.trans (Cube.peripheral_support_project e P Z p c y s red_s)
  have base_front : R.base.corner ∅ = (proj X o x,s₀) :=
    (Cube.endpoints k _ s₀).1.trans (Prod.ext front rfl)
  have base_back : R.base.corner {h} = (proj X o y,CutLocal.sheet X o y) := by
    have prod : R.base.product {h} Finset.Subset.rfl = gen E k := Finset.noncommProd_singleton ..
    have path : Path (cover X) (o,0) x.val (R.base.corner ∅) :=
      base_front.symm ▸ CutLocal.lifted X o x
    have next : Path (cover X) (o,0) y.val (R.base.corner {h}) := by
      rw [read,←prod]
      exact path.append (R.base.in_cube {h} Finset.Subset.rfl)
    exact path_end_unique _ next (CutLocal.lifted X o y)
  have start : R.corner ∅ = (q,s₀) := (RedCube.single_corners k edge s₀).1
  have end_ : R.corner {h} = (q',CutLocal.sheet X o y) :=
    ((RedCube.single_corners k edge s₀).2).trans
      (Prod.ext rfl (congrArg (fun t : Sheets X => t.2) (((Cube.endpoints k _ s₀).2).symm.trans base_back)))
  have lower : RedCube.Face (RedCube.vertex (q,s₀)) R :=
    start ▸ R.vertex_face (s := ∅) (Finset.empty_subset _)
  have upper : RedCube.Face (RedCube.vertex (q',CutLocal.sheet X o y)) R :=
    end_ ▸ R.vertex_face (s := {h}) Finset.Subset.rfl
  have low_read : Cube.word (Cube.incidence lower.base) = 1 := by
    have corner : (RedCube.vertex (q,s₀) : RedCube (Z c.label)).base.corner ∅ = R.base.corner ∅ :=
      (Cube.vertex_corner _).trans ((Cube.endpoints k _ s₀).1).symm
    rw [Cube.word_face]
    simpa only [Cube.unique_offset lower.base corner] using R.base.product_empty
  have to_y : ((Z c.label).vertex q',CutLocal.sheet X o y) = (proj X o y,CutLocal.sheet X o y) :=
    Prod.ext back rfl
  have high_read : Cube.word (Cube.incidence upper.base) = gen E k := by
    have corner : (RedCube.vertex (q',CutLocal.sheet X o y) : RedCube (Z c.label)).base.corner ∅ = R.base.corner {h} :=
      (Cube.vertex_corner _).trans (to_y.trans base_back.symm)
    rw [Cube.word_face]
    simp only [Cube.unique_offset upper.base corner,Cube.product]
    exact Finset.noncommProd_singleton ..
  have lifted : Path (cover X) (o,0) x.val (R.base.corner ∅) :=
    base_front.symm ▸ CutLocal.lifted X o x
  obtain ⟨base_site,base_eq,at_base_site⟩ := Cube.site_for_coordinate R.base lifted
  obtain ⟨w,w_face,w_shadow⟩ := augmented_site_of_projection Z (o,0) (originalRed Z c.label R) base_site base_eq.symm
  have at_w : siteCoordinate Z (o,0) w = x.val := by
    change Cube.coordinate (blackProjection Z (o,0) w) = x.val
    rw [w_shadow,at_base_site]
  have origin : Cube.AtPeripheralOrigin e P Z p c R x.val := ⟨r,point_r,red_r⟩
  have lift_le (src : AugmentedSite Z (o,0)) {A : RedCube (Z c.label)} (shape : src.face = originalRed Z c.label A)
      (sub : RedCube.Face A R)
      (coords : siteCoordinate Z (o,0) w = siteCoordinate Z (o,0) src * (Cube.word (Cube.incidence sub.base))⁻¹) :
      src ≤ w := by
    have le : src.face ≤ w.face := by rw [shape,w_face]; exact Cell.Face.red c.label sub
    have comparison := projected_red_read Z shape w_face le sub
    apply (augmented_le_iff_coordinates Z (o,0) sy ir src w).mpr
    exact ⟨le,comparison.symm ▸ coords⟩
  refine ⟨R,w,w_face,origin,at_w,lift_le u shape_u lower ?_,lift_le v shape_v upper ?_⟩
  · rw [at_w,coord_u,low_read,inv_one,mul_one]
  · rw [at_w,coord_v,high_read,read,mul_inv_cancel_right]

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.peripheral_vertex_edge

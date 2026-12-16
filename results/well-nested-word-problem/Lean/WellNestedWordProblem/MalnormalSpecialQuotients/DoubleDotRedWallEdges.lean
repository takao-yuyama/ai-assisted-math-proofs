import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotPeripheralWallLines
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinPeripheralSupportsAction

/-! A transverse edge whose vertices are in one developed peripheral
support has an actual red edge over it in the augmented complex. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.CubicalGeometry.Depth WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup
noncomputable section

variable {G L V I : Type} [GroupLaw G] [Fintype L] [Finite V]
variable {E : L → L → Prop} {X : Local E V} {o : V}
variable {D : Finset (Hyperplane X)} {t : Mask X} {a : Hyperplane X}
variable (e : G ≃* loops X o) (P : I → Subgroup G) (Z : I → Peripheral X) (p : PeripheralFrame X o Z)
variable [∀ i,Finite (Z i).W]

omit [Fintype L] in
/-- A vertex in a developed peripheral support projects consistently
to the base complex. -/
theorem peripheral_support_project (c : Coset P) (x : sites X o)
    (u : sites (Z c.label).Y (p c.label))
    (read : peripheralStart X o e p c * u.val = x.val) :
    (Z c.label).vertex (proj (Z c.label).Y (p c.label) u) = proj X o x := by
  have from_peripheral := (Z c.label).map_path (reaches (Z c.label).Y (p c.label) u)
  have route := peripheral_start_route X o e p c
  exact (proj_of_path X x (read ▸ route.append from_peripheral)).symm

/-- A designated red elevation above the initial corner of a red cube. -/
def AtPeripheralOrigin (c : Coset P) (R : RedCube (Z c.label)) (x : Artin E) : Prop :=
  ∃ v : sites (Z c.label).Y (p c.label),
    proj (Z c.label).Y (p c.label) v = R.point ∅ ∧
    peripheralStart X o e p c * v.val = x

omit [Fintype L] [Finite V] in
private theorem single_cast_start {b : L} {x x' y : V} (h : x = x')
    (k : X.edge b x y) (s : Mask X) :
    single b (h ▸ k : X.edge b x' y) s = single b k s := by
  subst x'
  rfl

/-- A positive edge across the designated cutting wall, with both
vertices in the same red elevation, is the base of a red 1-cell. -/
theorem red_cube_from_wall_edge (u : WallSite (D := D) (t := t) o a) (x : sites X o)
    (hx : x ∈ wallCarrier o u) (c : Coset P)
    (start : x ∈ peripheralSupport X o e P Z p c)
    (finish : oppositeVertex u x hx ∈ peripheralSupport X o e P Z p c) :
    ∃ R : RedCube (Z c.label), ∃ y : Sheets X,
      ∃ edge : (cover X).edge (color X a) (proj X o x,CutLocal.sheet X o x) y,
      R.base = line edge ∧ axisOf edge = a ∧ AtPeripheralOrigin e P Z p c R x.val := by
  obtain ⟨v,hv⟩ := start
  obtain ⟨w,hw⟩ := finish
  let Q := Z c.label
  let g := peripheralStart X o e p c
  have read : w.val = v.val*gen E (color X a) := by
    apply mul_left_cancel (a := g)
    rw [hw,←mul_assoc,hv]
    rfl
  have red : Q.Y.edge (color X a) (proj Q.Y (p c.label) v) (proj Q.Y (p c.label) w) :=
    projects_edge Q.Y (p c.label) _ v w read
  let projected := Q.map_edge _ red
  have start_vertex := peripheral_support_project e P Z p c x v hv
  let end_vertex := Q.vertex (proj Q.Y (p c.label) w)
  have actual : X.edge (color X a) (proj X o x) end_vertex := start_vertex ▸ projected
  obtain ⟨y,edge,label⟩ := edge_of_wall_position o u x hx.2
  have same : y = end_vertex := (X.injective_edges _).next edge actual
  have axis : wall X _ actual = a := by
    subst y
    exact label
  let s := CutLocal.sheet X o x
  let target := (end_vertex,s+unit X a)
  let moved : (cover X).edge (color X a) (proj X o x,s) target :=
    ⟨actual,by
      change s+unit X a = s+unit X (wall X _ actual)
      rw [axis]⟩
  let R := RedCube.single Q _ red s
  have geom : R.base = line moved :=
    (single_cast_start start_vertex projected s).symm
  exact ⟨R,target,moved,geom,axis,⟨v,rfl,hv⟩⟩

/-- A line in the black and red intersection supplies an actual
transverse red 1-cell in the same elevation. -/
theorem red_cube_from_wall_line (u : WallSite (D := D) (t := t) o a) (c : Coset P)
    (line_ : Line (metric X o))
    (inside : ∀ n, line_.atIndex n ∈ wallCarrier o u ∩ peripheralSupport X o e P Z p c)
    (super_ : ContainsLines (metric X o) (peripheralSupport X o e P Z p c)) :
    ∃ R : RedCube (Z c.label), ∃ y : Sheets X,
      ∃ edge : (cover X).edge (color X a)
        (proj X o (line_.atIndex 0),CutLocal.sheet X o (line_.atIndex 0)) y,
      R.base = line edge ∧ axisOf edge = a ∧
        AtPeripheralOrigin e P Z p c R (line_.atIndex 0).val := by
  let black (n : ℤ) := (inside n).1
  have other := opposite_line_in u line_ black _ super_ (fun i => (inside i).2)
  exact red_cube_from_wall_edge e P Z p u (line_.atIndex 0) (black 0) c
    (inside 0).2 (other 0)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube.red_cube_from_wall_line

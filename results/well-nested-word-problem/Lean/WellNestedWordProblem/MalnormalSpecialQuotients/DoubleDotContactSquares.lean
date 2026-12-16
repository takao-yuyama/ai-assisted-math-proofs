import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotContactConvexity
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotRedSquares

/-! Two neighbouring origins of an actual black-red attachment
lie on a red square in that same peripheral elevation. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.CubicalGeometry.Depth
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup
noncomputable section

variable {G L V I : Type} [GroupLaw G] [Fintype L] [Finite V]
variable {E : L → L → Prop} {X : Local E V} (o : V)
variable {D : Finset (Hyperplane X)} {t : Mask X} (a : Hyperplane X)
variable (e : G ≃* loops X o) (P : I → Subgroup G) (Z : I → Peripheral X) (p : PeripheralFrame X o Z)
variable [∀ i,Finite (Z i).W]

/-- The internal coordinates of the four vertices of the square
are realized by its four red edges in the given elevation. -/
theorem red_square_at_contact_origins (b : EdgeCarrierLabel (D := D) (t := t) o a)
    (c : Coset P) {x y : Artin E} (hx : x ∈ contactOrigins o a e P Z p b c)
    (hy : y ∈ contactOrigins o a e P Z p b c) (k : L)
    (near : y = x * gen E k) (comm : E (color X a) k) :
    let B := (Z c.label).Y
    let root := p c.label
    let g := peripheralStart X o e p c
    ∃ u v w z : sites B root,
      g*u.val = x ∧ g*v.val = x*gen E (color X a) ∧ g*w.val = y ∧ g*z.val = y*gen E (color X a) ∧
      B.edge (color X a) (proj B root u) (proj B root v) ∧
      B.edge k (proj B root u) (proj B root w) ∧
      B.edge k (proj B root v) (proj B root z) ∧
      B.edge (color X a) (proj B root w) (proj B root z) := by
  let B := (Z c.label).Y
  let root := p c.label
  let g := peripheralStart X o e p c
  have vertex {h : Artin E} (red : h ∈ peripheralCoordinates o e P Z p c) :
      ∃ q : sites B root, g*q.val = h := by
    obtain ⟨q,⟨u,read⟩,rfl⟩ := red
    exact ⟨u,read⟩
  obtain ⟨u,hu⟩ := vertex hx.2.1
  obtain ⟨v,hv⟩ := vertex hx.2.2
  obtain ⟨w,hw⟩ := vertex hy.2.1
  obtain ⟨z,hz⟩ := vertex hy.2.2
  have edge {r s : sites B root} (j : L) {f h : Artin E}
      (hr : g*r.val = f) (hs : g*s.val = h) (step : h = f*gen E j) :
      B.edge j (proj B root r) (proj B root s) := by
    apply projects_edge B root j r s
    apply mul_left_cancel (a := g)
    rw [hs,←mul_assoc,hr,step]
  have across : y*gen E (color X a) = (x*gen E (color X a))*gen E k := by
    rw [near,mul_assoc,mul_assoc,(gen_commute comm).eq]
  exact ⟨u,v,w,z,hu,hv,hw,hz,edge _ hu hv rfl,edge _ hu hw near,edge _ hv hz across,edge _ hw hz rfl⟩

/-- The square of neighbouring attachment origins is a red cube
which is lifted at the designated peripheral origin. -/
theorem red_contact_cube (b : EdgeCarrierLabel (D := D) (t := t) o a)
    (c : Coset P) (x y : sites X o) (hx : x.val ∈ contactOrigins o a e P Z p b c)
    (hy : y.val ∈ contactOrigins o a e P Z p b c) (k : L) (near : y.val = x.val * gen E k)
    (comm : E (color X a) k) (rev : E k (color X a)) (apart : color X a ≠ k)
    :
    ∃ R : RedCube (Z c.label),
      R.base.corner ∅ = (proj X o x,CutLocal.sheet X o x) ∧
      AtPeripheralOrigin e P Z p c R x.val := by
  obtain ⟨u,v,w,z,hu,hv,hw,hz,uv,uw,vz,wz⟩ :=
    red_square_at_contact_origins o a e P Z p b c hx hy k near comm
  let R := RedCube.square comm rev apart uv uw vz wz (CutLocal.sheet X o x)
  have base : (Z c.label).vertex (proj (Z c.label).Y (p c.label) u) = proj X o x :=
    peripheral_support_project e P Z p c x u hu
  refine ⟨R,?_,u,?_,hu⟩
  · simpa [R,RedCube.square,Cube.box,Cube.corner] using
      (Prod.ext base rfl : ((Z c.label).vertex (proj (Z c.label).Y (p c.label) u),CutLocal.sheet X o x) =
        (proj X o x,CutLocal.sheet X o x))
  · simp [R,RedCube.square]

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube.red_contact_cube

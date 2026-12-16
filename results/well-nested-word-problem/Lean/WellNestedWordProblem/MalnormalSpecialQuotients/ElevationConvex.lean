import WellNestedWordProblem.MalnormalSpecialQuotients.ElevationOverlap

/-! Translates of the selected peripheral carriers are convex
in the actual graph metric of the development. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Hull
open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.CubicalGeometry.Depth
attribute [local instance] Electric.Combing.toGroup
variable {G I:Type} [GroupLaw G] {seeds:List (Set G)} [Fintype I]

def regionMove (o:V seeds) (conn:∀g:G,(dualGraph seeds).Reachable o (translateChoice g o)) (g:G) (v:Region o):Region o:=
  ⟨translateChoice g v.val,(conn g).trans (translate_reachable g v.property)⟩

theorem move_distance (o:V seeds) (conn:∀g:G,(dualGraph seeds).Reachable o (translateChoice g o)) (g:G) (v w:Region o):
    (regionDistance o).d (regionMove o conn g v) (regionMove o conn g w)=(regionDistance o).d v w:=
  translated_distance g (v.property.symm.trans w.property)

theorem hull_points (o:V seeds) (Y:Set (V seeds)) (a:Arc (regionDistance o))
    (start:contains Y a.first.val) (finish:contains Y a.last.val) (i) (hi:i≤a.n):contains Y (a.v i).val:=by
  apply convex start finish
  refine ⟨a.first.property.symm.trans (a.v i).property,(a.v i).property.symm.trans a.last.property,?_⟩
  change (regionDistance o).d a.first (a.v i)+(regionDistance o).d (a.v i) a.last=(regionDistance o).d a.first a.last
  rw [a.from_first _ hi,a.to_last _ hi,a.endpoints];omega

def movedArc (o:V seeds) (conn:∀g:G,(dualGraph seeds).Reachable o (translateChoice g o)) (g:G) (a:Arc (regionDistance o)):Arc (regionDistance o) where
  n:=a.n
  v i:=regionMove o conn g (a.v i)
  iso i j ord valid:=(move_distance o conn g _ _).trans (a.iso _ _ ord valid)

theorem elevation_points (P:I→Subgroup G) (o:V seeds) (conn:∀g:G,(dualGraph seeds).Reachable o (translateChoice g o))
    (R:I→Nat) (c:Coset P) (a:Arc (regionDistance o)) (start:a.first∈elevation P o R c) (finish:a.last∈elevation P o R c)
    (i) (hi:i≤a.n):(a.v i)∈elevation P o R c:=by
  let g:=c.coset.out
  let b:=movedArc o conn g⁻¹ a
  have unmove (y z:Region o) (e:translateChoice g y.val=z.val):(regionMove o conn g⁻¹ z).val=y.val:=by
    change translateChoice g⁻¹ z.val=y.val
    rw [←e,translateChoice_mul,inv_mul_cancel,translateChoice_one]
  obtain ⟨y,hy,ys⟩:=start
  obtain ⟨z,hz,zt⟩:=finish
  let Y:=chunk (P c.label) o (R c.label)
  have hb:contains Y b.first.val:=(unmove y a.first ys).symm ▸ hy
  have he:contains Y b.last.val:=(unmove z a.last zt).symm ▸ hz
  refine ⟨b.v i,hull_points o Y b hb he i hi,?_⟩
  change translateChoice g (translateChoice g⁻¹ (a.v i).val)=(a.v i).val
  rw [translateChoice_mul,mul_inv_cancel,translateChoice_one]

theorem elevation_convex (P:I→Subgroup G) (o:V seeds) (conn:∀g:G,(dualGraph seeds).Reachable o (translateChoice g o))
    (R:I→Nat) (c:Coset P):SetConvex (regionDistance o) (elevation P o R c) 0:=
  fun a start finish i hi=>⟨a.v i,elevation_points P o conn R c a start finish i hi,((regionDistance o).refl _).le⟩

#print axioms elevation_convex
end WellNestedWordProblem.MalnormalSpecialQuotients.Hull


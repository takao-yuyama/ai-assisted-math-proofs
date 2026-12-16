import WellNestedWordProblem.RelativeSurfaceMaps.OpenFamily
import WellNestedWordProblem.RelativeSurfaceMaps.OpenMarkedMass
namespace WellNestedWordProblem.RelativeSurfaceMaps.OpenSeam.Weighted
open WellNestedWordProblem.SurfaceGraph WellNestedWordProblem.SurfaceGraph.Sewing WellNestedWordProblem.SurfaceGraph.Seam WellNestedWordProblem.RelativeSurfaceMaps.Rotation
open WellNestedWordProblem.RelativeSurfaceMaps.Relative
variable {P C I H U:Type} {X J:I→Type} [Group H] {t:MullerSchupp.GroupTree.Rooted U}
attribute [local instance] WNPlane.projectInstance
variable {a:MullerSchupp.GroupTree.Action H U t} [Fintype I] [∀i,Fintype (X i)] [∀i,Fintype (J i)] [∀i,Nonempty (J i)]
variable [Finite P] (B:BoundarySystem a X J C) (site:P→C) (onto:Function.Surjective site) (marked:C→Prop)
variable (tag:((i:I)×J i)→P) (location:∀z,B.land z=site (tag z))
variable (balance:∀p q:P,site p=site q→Nat.card (Fiber tag p)=Nat.card (Fiber tag q))

include location balance in
/-- The clean geometric sewing in Wilton 5.10, in explicit tree-action
coordinates. Two oppositely oriented copies reserve precisely one
original incidence fiber per marked cylinder. -/
theorem marked_sewing (many:∀c,¬marked c→Nontrivial (Fiber site c))
    (apart:∀i j,B.land i=B.land j→tag i≠tag j→B.approach i≠B.approach j)
    (target:Mark marked→H) (weight:Mark marked→ℕ) (positive:∀c,0<weight c)
    (fix:∀c,a.act (target c) (B.mid c.val)=B.mid c.val)
    (degrees:∀c,B.elem c.val=(target c)^weight c) (n:ℕ) (pos:0<n)
    (uniform:∀c:Mark marked,Nat.card (Fiber tag (anchor site onto c.val))*weight c=n)
    (none:Polygon.Open.Excludes H):
    ∃F:QuadraticFamily target,F.sheets=2*n ∧ F.defect=2*(∑i,((Nat.card (X i):ℤ)-1)):=by
  classical
  let R:=match_ site onto marked B tag balance
  let at_:=dest site onto marked tag
  have pos':0<2*n:=Nat.mul_pos (by decide) pos
  have where_ (k:Open site onto marked tag×Bool):B.double.land (Partial.openPort R k)=(at_ k).val:=by
    change B.land ((pattern site onto marked tag balance B.flag (.inr k)).1)=_
    rw [location];exact open_site site onto marked tag balance B.flag k.1 k.2
  have census (c:Mark marked):total at_ (weight∘at_) c=2*n:=by
    exact (mass site onto marked tag weight c).trans (by rw [Nat.mul_assoc,uniform c])
  obtain ⟨F,sheets,euler⟩:=Partial.assemble B.double R (welding site onto marked B tag balance many location apart)
    Subtype.val at_ where_ target weight positive fix degrees (2*n) pos' census none
  refine ⟨F,sheets,?_⟩
  rw [euler,Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i _
  simp [two_mul];ring
#print axioms marked_sewing
end WellNestedWordProblem.RelativeSurfaceMaps.OpenSeam.Weighted

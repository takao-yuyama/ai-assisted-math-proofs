import WellNestedWordProblem.MalnormalSpecialQuotients.TreePieceQuasiconvexity
import WellNestedWordProblem.MalnormalSpecialQuotients.CoarseEdgeOrbitTransfer

/-! Choose an anchor for each orbit of vertices in the support
tree of a wall. At every vertex the corresponding group piece
is a single coset of the wall stabilizer at that vertex. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.Transverse
open WellNestedWordProblem.MalnormalSpecialQuotients
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G V I : Type} [GroupLaw G] [MulAction G V]
variable (H : Subgroup G) (r : I → V) (anchor : I → G)

def vertexGroupPiece (v : V) : Set G :=
  {x | ∃ (i : I) (h : H),h.val • r i=v ∧ x=h.val*anchor i}

theorem vertex_group_piece_equivariant (h : H) (v : V) (x : G) :
    h.val*x∈vertexGroupPiece H r anchor (h.val • v) ↔ x∈vertexGroupPiece H r anchor v := by
  constructor
  · rintro ⟨i,k,atV,eq⟩
    refine ⟨i,h⁻¹*k,?_ ,?_⟩
    · change (h.val⁻¹*k.val) • r i=v
      rw [mul_smul,atV,inv_smul_smul]
    · change x=(h.val⁻¹*k.val)*anchor i
      rw [mul_assoc,←eq,inv_mul_cancel_left]
  · rintro ⟨i,k,atV,eq⟩
    exact ⟨i,h*k,by change (h.val*k.val) • r i=h.val • v; rw [mul_smul,atV],
      by change h.val*x=h.val*k.val*anchor i;rw [eq,mul_assoc]⟩

variable (disjoint : ∀ i j (h : H), h.val • r i=r j → i=j)

include disjoint in
theorem vertex_group_piece_at_representative (i : I) :
    vertexGroupPiece H r anchor (r i)=
      (· * anchor i) '' ((H⊓MulAction.stabilizer G (r i) : Subgroup G) : Set G) := by
  ext x
  constructor
  · rintro ⟨j,h,atV,eq⟩
    obtain rfl : j=i := disjoint j i h atV
    exact ⟨h.val,⟨h.property,atV⟩,eq.symm⟩
  · rintro ⟨h,hFix,rfl⟩
    exact ⟨i,⟨h,hFix.1⟩,hFix.2,rfl⟩

theorem vertex_group_piece_at_translate (i : I) (h : H) :
    vertexGroupPiece H r anchor (h.val • r i)=(h.val*·) '' vertexGroupPiece H r anchor (r i) := by
  ext x
  constructor
  · intro hx
    have eq : h.val*(h.val⁻¹*x)=x := mul_inv_cancel_left ..
    exact ⟨_,(vertex_group_piece_equivariant H r anchor h (r i) _).mp
      (Eq.mp (congrArg (fun a=>a∈vertexGroupPiece H r anchor (h.val • r i)) eq.symm) hx),eq⟩
  · rintro ⟨y,hy,rfl⟩
    exact (vertex_group_piece_equivariant H r anchor h (r i) y).mpr hy

include disjoint in
theorem vertex_group_piece_orbit_bank (i : I) (h : H) :
    letI : MulAction G G := {smul := (· * ·),one_smul := one_mul,mul_smul := mul_assoc}
    HasOrbitBank (H⊓MulAction.stabilizer G (h.val • r i))
      (vertexGroupPiece H r anchor (h.val • r i)) := by
  let _ : MulAction G G := {smul := (· * ·),one_smul := one_mul,mul_smul := mul_assoc}
  let v := h.val • r i
  refine ⟨Unit,inferInstance,fun _=>h.val*anchor i,?_⟩
  ext x
  constructor
  · rintro ⟨_,k,rfl⟩
    have hv : k.val • v=v := k.property.2
    let y : H := ⟨k.val,k.property.1⟩
    exact ⟨i,y*h,by change (k.val*h.val) • r i=v; rw [mul_smul];exact hv,
      by change k.val*(h.val*anchor i)=k.val*h.val*anchor i;rw [mul_assoc]⟩
  · rintro ⟨j,k,atV,rfl⟩
    have same : j=i := disjoint j i (h⁻¹*k) (by
      change (h.val⁻¹*k.val) • r j=r i
      rw [mul_smul,atV,inv_smul_smul])
    subst j
    let z := k*h⁻¹
    have atZ : z.val • v=v := by
      change (k.val*h.val⁻¹) • (h.val • r i)=v
      rw [mul_smul,inv_smul_smul]
      exact atV
    exact ⟨(),⟨z.val,z.property,atZ⟩,by
      change (k.val*h.val⁻¹)*(h.val*anchor i)=k.val*anchor i
      rw [mul_assoc,inv_mul_cancel_left]⟩

variable {T : Type} {ev : T → G} (m : Marking ev)

include disjoint in
theorem uniform_vertex_group_piece_quasiconvexity [Finite I] (C : ℕ)
    (hyp : Rips.FourPoint (wordDistance m) C)
    (near : ∀ i,∃ R,SetConvex (wordDistance m)
      ((H⊓MulAction.stabilizer G (r i) : Subgroup G) : Set G) R) :
    ∃ R,∀ i (h : H),SetConvex (wordDistance m) (vertexGroupPiece H r anchor (h.val • r i)) R := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  let D := wordDistance m
  have iso (g x y : G) : D.d (g*x) (g*y)=D.d x y := MullerSchupp.CenterGeometry.dist_translate m.norm g x y
  have intrinsic (i : I) : ∃ R,SetConvex D (vertexGroupPiece H r anchor (r i)) R := by
    obtain ⟨R,convex⟩ := near i
    let K := H⊓MulAction.stabilizer G (r i)
    let B := D.d 1 (anchor i)
    rw [vertex_group_piece_at_representative H r anchor disjoint i]
    refine ⟨R+4*B+C,hausdorff (OrdinaryHyperbolicity.geodesic m) C hyp (K : Set G) _ R B convex ?_ ?_⟩
    · rintro _ ⟨k,mem,rfl⟩
      exact ⟨k,mem,by
        rw [D.symm]
        exact (by simpa only [mul_one] using (iso k 1 (anchor i)).le)⟩
    · intro k mem
      exact ⟨k*anchor i,⟨k,mem,rfl⟩,by simpa only [mul_one] using (iso k 1 (anchor i)).le⟩
  choose R proof using intrinsic
  refine ⟨Finset.univ.sup R,?_⟩
  intro i h
  rw [vertex_group_piece_at_translate H r anchor i h]
  intro p a b j hB
  obtain ⟨z,inZ,close⟩ := (translate m _ _ (proof i) h.val) p a b j hB
  exact ⟨z,inZ,close.trans (Finset.le_sup (f:=R) (Finset.mem_univ i))⟩

theorem uniform_vertex_group_piece_nearness [Finite I] :
    ∃ R,∀ v,∀ x∈vertexGroupPiece H r anchor v,NearSet (wordDistance m) H x R := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  let D := wordDistance m
  let R := Finset.univ.sup (fun i : I=>D.d (anchor i) 1)
  refine ⟨R,?_⟩
  rintro v _ ⟨i,h,_,rfl⟩
  refine ⟨h.val,h.property,?_⟩
  have eq : D.d (h.val*anchor i) (h.val*1)=D.d (anchor i) 1 :=
    MullerSchupp.CenterGeometry.dist_translate m.norm h.val (anchor i) 1
  rw [mul_one] at eq
  exact eq.trans_le (Finset.le_sup (f:=fun i=>D.d (anchor i) 1) (Finset.mem_univ i))

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.uniform_vertex_group_piece_quasiconvexity

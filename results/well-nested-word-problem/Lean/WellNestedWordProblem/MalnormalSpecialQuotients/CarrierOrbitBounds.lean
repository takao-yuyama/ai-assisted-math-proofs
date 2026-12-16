import WellNestedWordProblem.MalnormalSpecialQuotients.ClusterAction
import Mathlib.GroupTheory.Index

/-! An equivariant disjoint collection of black chambers in a
cocompact space has cocompact stabilizers. Passing to an arbitrary
finite-index subgroup retains a bounded-orbit neighbourhood.
Both bounds concern the actual subgroups fixing the labels. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ClusterAction
open WellNestedWordProblem.Geometry WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex
noncomputable section
variable {G V A:Type} [Group G] [MulAction G V] [MulAction G A] {D:Distance V}
variable (o:V) (iso:∀g:G,∀x y:V,D.d (g•x) (g•y)=D.d x y)

include iso in
theorem chamber_orbit (F:Finset V) (cover:∀x:V,∃g:G,g•x∈F)
    (ch:A→Set V) (stable:∀g:G,∀a,∀x∈ch a,g•x∈ch (g•a))
    (apart:∀a b,∀x∈ch a,x∈ch b→a=b) (a:A):∃B:Nat,ch a⊆orbitNear (D:=D) o (MulAction.stabilizer G a) B:=by
  classical
  let rep (x:V):G:=if e:∃g:G,x∈ch (g•a) then e.choose else 1
  let size (x:V):=D.d x ((rep x)•o)
  refine ⟨F.sup size,?_⟩
  intro x hx
  obtain ⟨g,hg⟩:=cover x
  let z:=g•x
  have inc:z∈ch (g•a):=stable g a x hx
  have ex:∃s:G,z∈ch (s•a):=⟨g,inc⟩
  have same:g•a=rep z•a:=apart _ _ _ inc (by simpa only [rep,dite_eq_left ex] using ex.choose_spec)
  let h:=g⁻¹*rep z
  have fixed:h•a=a:=by dsimp [h];rw [mul_smul,←same,inv_smul_smul]
  have d:=iso g x (h•o)
  rw [smul_smul,show g*h=rep z by dsimp [h];group] at d
  exact ⟨⟨h,fixed⟩,d.symm.le.trans (Finset.le_sup (f:=size) hg)⟩

theorem restrict_cocompact (F:Finset V) (cover:∀x:V,∃g:G,g•x∈F) (H:Subgroup G) [H.FiniteIndex]:
    ∃A:Finset V,∀x:V,∃h:H,h.val•x∈A:=by
  classical
  letI:=Fintype.ofFinite (G⧸H)
  let S:Finset G:=Finset.univ.image (fun q:G⧸H=>q.out)
  let A:=S.biUnion (fun g=>F.image (fun x=>g⁻¹•x))
  refine ⟨A,?_⟩
  intro x
  obtain ⟨g,hg⟩:=cover x
  let q:G⧸H:=QuotientGroup.mk g
  have inside:q.out⁻¹*g∈H:=QuotientGroup.eq.mp (QuotientGroup.out_eq' q)
  refine ⟨⟨_,inside⟩,Finset.mem_biUnion.mpr ⟨q.out,Finset.mem_image.mpr ⟨q,Finset.mem_univ _,rfl⟩,?_⟩⟩
  exact Finset.mem_image.mpr ⟨_,hg,(mul_smul q.out⁻¹ g x).symm⟩

include iso in
theorem subgroup_near (H K:Subgroup G) [K.FiniteIndex] (R:Nat):
    ∃B:Nat,orbitNear (D:=D) o H R⊆orbitNear (D:=D) o (H⊓K) B:=by
  classical
  let L:=K.comap H.subtype
  letI : L.FiniteIndex:=inferInstanceAs (K.comap H.subtype).FiniteIndex
  letI:=Fintype.ofFinite (H⧸L)
  let length (q:H⧸L):=D.d o ((q.out.val)•o)
  let B:=Finset.univ.sup length
  refine ⟨R+B,?_⟩
  rintro x ⟨h,dist⟩
  let q:H⧸L:=QuotientGroup.mk h⁻¹
  let k:H:=h*q.out
  have cin:q.out⁻¹*h⁻¹∈L:=QuotientGroup.eq.mp (QuotientGroup.out_eq' q)
  have in_:k∈L:=by simpa only [mul_inv_rev,inv_inv,k] using L.inv_mem cin
  have near:D.d (h.val•o) (k.val•o)≤B:=by
    have shift:=iso h.val o (q.out.val•o)
    rw [smul_smul] at shift
    exact shift.le.trans (Finset.le_sup (f:=length) (Finset.mem_univ q))
  exact ⟨⟨k.val,k.property,in_⟩,(D.triangle x (h.val•o) (k.val•o)).trans (Nat.add_le_add dist near)⟩

#print axioms chamber_orbit
#print axioms subgroup_near
end
end WellNestedWordProblem.MalnormalSpecialQuotients.ClusterAction

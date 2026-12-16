import WellNestedWordProblem.MalnormalSpecialQuotients.ProperLines
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Data.Finset.Lattice.Fold

/-! A coarse intersection of two cocompact subgroup orbits is
cocompact under their intersection. Relative displacements of
pairs of representatives range over a finite ball. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore
noncomputable section
variable {G V:Type} [Group G] [MulAction G V] {D:Distance V}
variable (o:V) (iso:∀g:G,∀x y:V,D.d (g•x) (g•y)=D.d x y)
variable (properOrbit:∀R:Nat,{g:G|D.d o (g•o)≤R}.Finite)

def orbitNear (H:Subgroup G) (r:Nat):Set V:={x|∃a:H,D.d x (a.val•o)≤r}

include iso properOrbit in
theorem intersection_cocompact (H P:Subgroup G) (r s:Nat):∃B:Nat,∀x∈orbitNear (D:=D) o H r∩orbitNear (D:=D) o P s,
    ∃g:G,g∈H∧g∈P∧D.d o (g•x)≤B:=by
  classical
  let F:=(properOrbit (r+s)).toFinset
  let pairs (t:G):Prop:=∃h:H,∃p:P,h.val⁻¹*p.val=t
  let rep (t:G):G:=if e:pairs t then e.choose.val else 1
  let B:=F.sup (fun t=>D.d o (rep t•o))
  refine ⟨B+r,?_⟩
  rintro x ⟨⟨h,dh⟩,⟨p,dp⟩⟩
  let t:=h.val⁻¹*p.val
  have e:pairs t:=⟨h,p,rfl⟩
  let a:=e.choose
  let b:=e.choose_spec.choose
  have ab:a.val⁻¹*b.val=t:=e.choose_spec.choose_spec
  have eq:rep t=a.val:=by simp only [rep,dite_eq_left e,a]
  have inside:t∈F:=by
    apply (properOrbit _).mem_toFinset.mpr
    have old:=iso h.val o (t•o)
    rw [smul_smul,show h.val*t=p.val by dsimp [t];group] at old
    have tri:=D.triangle (h.val•o) x (p.val•o)
    rw [D.symm (h.val•o) x,old] at tri
    exact tri.trans (Nat.add_le_add dh dp)
  let g:=a.val*h.val⁻¹
  have other:g=b.val*p.val⁻¹:=by
    calc
      g = a.val*(t*p.val⁻¹) := by dsimp [g,t];group
      _ = b.val*p.val⁻¹ := by rw [←ab];group
  refine ⟨g,H.mul_mem a.property (H.inv_mem h.property),other ▸ P.mul_mem b.property (P.inv_mem p.property),?_⟩
  have bound:=Finset.le_sup (f:=fun t:G=>D.d o (rep t•o)) inside
  rw [eq] at bound
  have shift:=iso g (h.val•o) x
  rw [smul_smul,show g*h.val=a.val by dsimp [g];group,D.symm (h.val•o) x] at shift
  exact (D.triangle o (a.val•o) (g•x)).trans (Nat.add_le_add bound (shift.le.trans dh))

#print axioms intersection_cocompact
end
end WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex

import WellNestedWordProblem.CubicalGeometry.FillingWeights
import WellNestedWordProblem.CubicalGeometry.PolygonSelectedSides

/-! The abstract cut-length surgery applies to every actual labelled
electric geodesic spelling of a cut on either side of the diagram. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup
variable {G T I : Type} [GroupLaw G] {ev : T → G} {m : Marking ev} {P : I → Subgroup G}

noncomputable def cutLength (m : Marking ev) (P : I → Subgroup G) (g : G) := (electricDistance m P).d 1 g

theorem cut_displacement (m : Marking ev) (P : I → Subgroup G) (x y : G) :
    cutLength m P (x⁻¹*y)=(electricDistance m P).d x y := by
  have eq := electric_translate m P x 1 (x⁻¹*y)
  simpa [cutLength] using eq.symm

theorem same_carrier {u : Coset P} {x y : G} (hx : x∈carrier P u) (hy : y∈carrier P u) : x⁻¹*y∈P u.label :=
  QuotientGroup.eq.mp (coset_mk_inj P u.label (hx.trans hy.symm))

theorem left_source (x t hol : G) (p : TaggedArc m P) (src : p.path.first=x) (dst : p.path.last=x*t)
    (u : Coset P) (bad : ¬p.avoids u) : Breaks P (cutLength m P) u x t hol := by
  classical
  unfold TaggedArc.avoids at bad
  push Not at bad
  obtain ⟨k,hk,hit⟩ := bad
  have step := p.step k hk
  rw [hit] at step
  let h : P u.label := ⟨(p.path.v k)⁻¹*p.path.v (k+1),same_carrier step.1 step.2⟩
  let a := x⁻¹*p.path.v k
  let b := (p.path.v (k+1))⁻¹*(x*t)
  have costA : cutLength m P a=k := by
    rw [show a=x⁻¹*p.path.v k from rfl,cut_displacement,←src,p.path.from_first _ (by omega)]
  have costB : cutLength m P b=p.path.n-(k+1) := by
    rw [show b=(p.path.v (k+1))⁻¹*(x*t) from rfl,cut_displacement,←dst,p.path.to_last _ (by omega)]
  have total : cutLength m P t=p.path.n := by
    have eq := cut_displacement m P x (x*t)
    simp only [inv_mul_cancel_left] at eq
    rw [eq,←dst,←src]
    exact p.path.from_first _ le_rfl
  refine ⟨u.label,h,a,b,by dsimp [a,b,h]; group,by omega,Or.inl ?_⟩
  simpa [a,mul_assoc,carrier] using step.1

theorem right_source (x t hol : G) (p : TaggedArc m P) (src : p.path.first=x*t*hol)
    (dst : p.path.last=x*t*hol*t⁻¹) (u : Coset P) (bad : ¬p.avoids u) : Breaks P (cutLength m P) u x t hol := by
  classical
  unfold TaggedArc.avoids at bad
  push Not at bad
  obtain ⟨k,hk,hit⟩ := bad
  have step := p.step k hk
  rw [hit] at step
  let h : P u.label := ⟨(p.path.v (k+1))⁻¹*p.path.v k,same_carrier step.2 step.1⟩
  let a := p.path.last⁻¹*p.path.v (k+1)
  let b := (p.path.v k)⁻¹*p.path.first
  have costA : cutLength m P a=p.path.n-(k+1) := by
    rw [show a=p.path.last⁻¹*p.path.v (k+1) from rfl,cut_displacement,(electricDistance m P).symm,p.path.to_last _ (by omega)]
  have costB : cutLength m P b=k := by
    rw [show b=(p.path.v k)⁻¹*p.path.first from rfl,cut_displacement,(electricDistance m P).symm,p.path.from_first _ (by omega)]
  have total : cutLength m P t=p.path.n := by
    have eq := cut_displacement m P p.path.last p.path.first
    have dir : p.path.last⁻¹*p.path.first=t := by rw [src,dst]; group
    rw [dir,(electricDistance m P).symm] at eq
    exact eq.trans (p.path.from_first _ le_rfl)
  refine ⟨u.label,h,a,b,by dsimp [a,b,h]; rw [src,dst]; group,by omega,Or.inr ?_⟩
  simpa [b,src,mul_assoc,carrier] using step.1

private theorem geodesic_exists (m : Marking ev) (P : I → Subgroup G) (x y : G) :
    ∃a : TaggedArc m P, a.path.first=x ∧ a.path.last=y := by
  obtain ⟨p,px,py,_⟩ := electric_geodesic m P x y
  obtain ⟨a,rfl⟩ := supply p
  exact ⟨a,px,py⟩

noncomputable def connector (m : Marking ev) (P : I → Subgroup G) (x y : G) : TaggedArc m P :=
  (geodesic_exists m P x y).choose
@[simp] theorem connector_first (x y : G) : (connector m P x y).path.first=x := (geodesic_exists m P x y).choose_spec.1
@[simp] theorem connector_last (x y : G) : (connector m P x y).path.last=y := (geodesic_exists m P x y).choose_spec.2

#print axioms left_source
#print axioms right_source
end WellNestedWordProblem.CubicalGeometry.Depth.FillingWords

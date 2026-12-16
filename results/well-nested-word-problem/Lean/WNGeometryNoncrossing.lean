import WNGeometryMultibandHalfspaces
import WNGeometryVoteTree

/-! If no translate separates a cyclic pole pair, the orbit of each
component is compatible. This includes the two-component case. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open Set
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}

theorem same_orbit_components (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    {h:G} {p q:Boundary (wordDistance m) (1:G)} (inject:Function.Injective (fun z:Int=>h^z))
    (pos:Shadows m (repr p) (fun n=>h^n)) (neg:Shadows m (repr q) (fun n=>h⁻¹^n))
    (sides:∀x∈({p,q}:Set _)ᶜ,p∈closure (connectedComponentIn ({p,q}:Set _)ᶜ x))
    (J:Subgroup G) (uncrossed:∀g∈J,Disjoint ((boundaryAction m C hyp g) '' ({p,q}:Set _)) {p,q} →
      q∈connectedComponentIn ((boundaryAction m C hyp g) '' ({p,q}:Set _))ᶜ p)
    {u v:Boundary (wordDistance m) (1:G)} (hv:v∈({p,q}:Set _)ᶜ) (g:G) (member:g∈J) :
    Compatible (connectedComponentIn ({p,q}:Set _)ᶜ u)
      ((boundaryAction m C hyp g) '' connectedComponentIn ({p,q}:Set _)ᶜ v) := by
  classical
  let P:=({p,q}:Set _)
  let α:=boundaryAction m C hyp
  let f:=α g
  rw [f.image_connectedComponentIn hv,f.image_compl]
  rcases pole_pair_orbits m C hyp inject pos neg g with equal|dis
  · rw [equal]
    by_cases eq:connectedComponentIn Pᶜ u=connectedComponentIn Pᶜ (f v)
    · exact Or.inr (Or.inl eq.subset)
    · left; exact Set.disjoint_left.mpr (fun z hu hv=>eq ((connectedComponentIn_eq hu).trans (connectedComponentIn_eq hv).symm))
  · have undo (x) : f (α g⁻¹ x)=x := by
      change α g (α g⁻¹ x)=x; rw [←Homeomorph.mul_apply,←map_mul,mul_inv_cancel,map_one]; rfl
    have dis' : Disjoint (α g⁻¹ '' P) P := by
      apply Set.disjoint_left.mpr; rintro _ ⟨z,inP,rfl⟩ inside
      exact Set.disjoint_left.mp dis (mem_image_of_mem f inside) (by rw [undo]; exact inP)
    have img:f '' (α g⁻¹ '' P)=P := by rw [image_image]; simp only [undo,image_id'] 
    have pin:p∈(α g⁻¹ '' P)ᶜ := fun hp=>Set.disjoint_left.mp dis' hp (by simp [P])
    have mapq:=mem_image_of_mem f (uncrossed g⁻¹ (J.inv_mem member) dis')
    rw [f.image_connectedComponentIn pin,f.image_compl,img] at mapq
    have link:=uncrossed g member dis
    have names : f '' P={f p,f q} := by simp [P]
    change q∈connectedComponentIn (f '' P)ᶜ p at link
    change Compatible (connectedComponentIn Pᶜ u) (connectedComponentIn (f '' P)ᶜ (f v))
    rw [names] at link ⊢
    exact component_compatible link mapq sides

theorem component_orbit_on (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    {h:G} {p q:Boundary (wordDistance m) (1:G)} (inject:Function.Injective (fun z:Int=>h^z))
    (pos:Shadows m (repr p) (fun n=>h^n)) (neg:Shadows m (repr q) (fun n=>h⁻¹^n))
    (sides:∀x∈({p,q}:Set _)ᶜ,p∈closure (connectedComponentIn ({p,q}:Set _)ᶜ x))
    (J:Subgroup G) (uncrossed:∀g∈J,Disjoint ((boundaryAction m C hyp g) '' ({p,q}:Set _)) {p,q} →
      q∈connectedComponentIn ((boundaryAction m C hyp g) '' ({p,q}:Set _))ᶜ p)
    {u:Boundary (wordDistance m) (1:G)} (hu:u∈({p,q}:Set _)ᶜ) (g:G) (member:g∈J) :
    Compatible (connectedComponentIn ({p,q}:Set _)ᶜ u)
      ((boundaryAction m C hyp g) '' connectedComponentIn ({p,q}:Set _)ᶜ u) :=
  same_orbit_components m C hyp inject pos neg sides J uncrossed hu g member

theorem component_orbit_of_noncrossing (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    {h:G} {p q:Boundary (wordDistance m) (1:G)} (inject:Function.Injective (fun z:Int=>h^z))
    (pos:Shadows m (repr p) (fun n=>h^n)) (neg:Shadows m (repr q) (fun n=>h⁻¹^n))
    (sides:∀x∈({p,q}:Set _)ᶜ,p∈closure (connectedComponentIn ({p,q}:Set _)ᶜ x))
    (uncrossed:∀g:G,Disjoint ((boundaryAction m C hyp g) '' ({p,q}:Set _)) {p,q} →
      q∈connectedComponentIn ((boundaryAction m C hyp g) '' ({p,q}:Set _))ᶜ p)
    {u:Boundary (wordDistance m) (1:G)} (hu:u∈({p,q}:Set _)ᶜ) (g:G) :
    Compatible (connectedComponentIn ({p,q}:Set _)ᶜ u)
      ((boundaryAction m C hyp g) '' connectedComponentIn ({p,q}:Set _)ᶜ u) :=
  component_orbit_on m C hyp inject pos neg sides ⊤ (fun g _=>uncrossed g) hu g (Subgroup.mem_top _)

#print axioms component_orbit_of_noncrossing
end WellNestedWordProblem.Geometry.RayBoundary

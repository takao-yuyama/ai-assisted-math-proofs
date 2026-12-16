import WNGeometryFiberStabilizers

/-! In every equivariant quotient of a marked group, the nondegenerate
connected fibres are covered by at most one orbit for each original
peripheral direction, even if the quotient is not locally connected. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open Set
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.Relative WellNestedWordProblem.Geometry.Electric WellNestedWordProblem.Geometry.Itineraries WellNestedWordProblem.Geometry.Layers WellNestedWordProblem.Geometry.ElectricAdmissible
attribute [local instance] Electric.Combing.toGroup
variable {G T J I:Type} [GroupLaw G] {ev:T→G} {A:Axes G J I}
variable (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
local notation "Y" => Boundary (wordDistance m) (1:G)
local notation "β" => boundaryAction m C hyp
variable {Z:Type} [TopologicalSpace Z] [T1Space Z]

/-- Conjugating a signed axis generator back to the identity
identifies its fixed points with those of the original generator. -/
theorem untranslate_axis (a g:G) (sign:Bool) (p:Y)
    (fix:β (axisGenerator g a sign) p=p):β a (β g⁻¹ p)=β g⁻¹ p:=by
  let d:=if sign then a⁻¹ else a
  have cancel:d*g⁻¹=g⁻¹*axisGenerator g a sign:=by simp [d,axisGenerator,MulAut.conj_apply,mul_assoc]
  have dfix:β d (β g⁻¹ p)=β g⁻¹ p:=by
    rw [←Homeomorph.mul_apply,←map_mul,cancel,map_mul,Homeomorph.mul_apply,fix]
  cases sign with
  | false => exact dfix
  | true =>
    change β a⁻¹ (β g⁻¹ p)=β g⁻¹ p at dfix
    rw [map_inv,Homeomorph.inv_apply] at dfix
    exact (congrArg (β a) dfix).symm.trans ((β a).apply_symm_apply _)

theorem finite_orbits_of_connected_fibers (P:Presentation A) (sound:SoundReps A P)
    (big:Powers.BigPowers A.gen) (wp:WellNestedMCFG.IsWellNestedMCFL {w | MullerSchupp.GrammarDifferences.read ev w=1})
    {a b k K:Nat} (law:MarkedPolygonLaw (MullerSchupp.Layers.Edge ev) (metric m P) a b k K)
    (α:G→*Z≃ₜZ) (q:Y→Z) (cont:Continuous q) (equiv:∀g x,q (β g x)=α g (q x)):
    ∃r:J→Y,(∀j,Shadows m (repr (r j)) (fun n=>(A.gen (A.base j))^n)) ∧
      ∀z:Z,IsConnected (q ⁻¹' {z}) → (q ⁻¹' {z}).Nontrivial → ∃j∈P.tags,∃g:G,α g (q (r j))=z:=by
  classical
  let _ : T2Space Y:=hausdorff_boundary m C hyp
  let _ : CompactSpace Y:=compact_boundary m C hyp
  choose r s rs hp hn using (fun j:J=>exists_power_poles m C hyp wp (A.gen (A.base j)) (axis_injective big j))
  refine ⟨r,hp,?_⟩
  intro z connected large
  let F:=q ⁻¹' {z};let D:={p:Y | PeripheralRay m P (repr p).pt}
  obtain ⟨⟨B,blocked⟩,embedded,C₀,hyp₀⟩:=OrdinaryHyperbolicity.marked_grammar_geometry m P sound big wp law
  let _ : TotallySeparatedSpace (Dᶜ:Set Y):=nonperipheral_totally_separated m P sound big embedded C₀ hyp₀ B blocked
  have de:=poles_dense_in_continuum D F (totallyDisconnectedSpace_subtype_iff.mp inferInstance)
    (isClosed_singleton.preimage cont) connected large
  let _ : Nonempty F:=connected.nonempty.to_subtype
  obtain ⟨p,du⟩:=de.nonempty
  obtain ⟨g,j,R,near⟩:=du
  obtain ⟨sign,shadow⟩:=peripheral_shadows m P big (repr p.val) g j R near
  obtain ⟨_,_,fix⟩:=tracks_axis_generator m C hyp p.val g (A.gen (A.base j)) sign (axis_injective big j) shadow
  let d:=A.gen (A.base j)
  let u:=β g⁻¹ p.val
  have afix:β d u=u:=untranslate_axis m C hyp _ _ _ _ fix
  let w:=q u
  have pz:q p.val=z:=p.2
  have wz:w=α g⁻¹ z:=by change q (β g⁻¹ p.val)=_;rw [equiv,pz]
  have non:(q ⁻¹' {w}).Nontrivial:=by
    obtain ⟨x,hx,y,hy,ne⟩:=large
    refine ⟨β g⁻¹ x,?_,β g⁻¹ y,?_,(β g⁻¹).injective.ne ne⟩
    · change q (β g⁻¹ x)=w;rw [equiv,wz,show q x=z from hx]
    · change q (β g⁻¹ y)=w;rw [equiv,wz,show q y=z from hy]
  have fixed:α d w=w:=(equiv d u).symm.trans (congrArg q afix)
  have both:=nondegenerate_fixed_fiber m C hyp α q cont equiv (axis_injective big j) (hp j) (hn j) fixed non
  exact ⟨j,P.allTags j,g,by rw [both.1,wz,map_inv,Homeomorph.inv_apply,Homeomorph.apply_symm_apply]⟩

#print axioms finite_orbits_of_connected_fibers
end WellNestedWordProblem.Geometry.RayBoundary

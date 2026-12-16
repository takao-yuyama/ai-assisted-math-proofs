import WNGeometryPeripheralEnlargement
import WNGeometryPeripheralSubgroups

/-! Subgroup enlargement for actual conjugates of the designated
peripheral subgroups in the electric Cayley graph. -/
namespace WellNestedWordProblem.Geometry.Quasiconvex
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Relative WellNestedWordProblem.Geometry.Electric WellNestedWordProblem.Geometry.Itineraries
attribute [local instance] Electric.Combing.toGroup
variable {G T J I : Type} [GroupLaw G] {ev:T→G} {A:Axes G J I}

theorem conjugate_malnormal (P:Subgroup G) (old:∀g,g∉P → Finite (P⊓P.map (MulAut.conj g).toMonoidHom:Subgroup G))
    (c:G) :
    ∀h,h∉P.map (MulAut.conj c).toMonoidHom →
      Finite (P.map (MulAut.conj c).toMonoidHom⊓(P.map (MulAut.conj c).toMonoidHom).map (MulAut.conj h).toMonoidHom:Subgroup G) := by
  intro h non
  let J := P.map (MulAut.conj c).toMonoidHom
  let z := c⁻¹*h*c
  have undo (v:G) (hv:v∈J) : c⁻¹*v*c∈P := by
    obtain ⟨p,hp,e⟩ := hv
    change c*p*c⁻¹=v at e
    simpa [←e,mul_assoc] using hp
  have znot : z∉P := by
    intro hz
    apply non
    exact ⟨z,hz,by change c*(c⁻¹*h*c)*c⁻¹=h; group⟩
  let oldJ := P⊓P.map (MulAut.conj z).toMonoidHom
  let _ : Finite oldJ := old z znot
  let newJ := J⊓J.map (MulAut.conj h).toMonoidHom
  have transport (x:newJ) : c⁻¹*x.val*c∈oldJ := by
    obtain ⟨k,hk,e⟩ := x.property.2
    change h*k*h⁻¹=x.val at e
    refine ⟨undo _ x.property.1,⟨c⁻¹*k*c,undo _ hk,?_⟩⟩
    change (c⁻¹*h*c)*(c⁻¹*k*c)*(c⁻¹*h*c)⁻¹=c⁻¹*x.val*c
    rw [←e]; group
  apply Finite.of_injective (fun x:newJ => (⟨c⁻¹*x.val*c,transport x⟩:oldJ))
  intro a b e
  exact Subtype.ext (mul_left_cancel (mul_right_cancel (congrArg Subtype.val e)))


/-- Cover a whole product cP by right cosets while retaining the original
quasiconvex virtually free subgroup. -/
theorem cover_peripheral (m:Marking ev) (P:Presentation A) (sound:SoundReps A P)
    (big:Powers.BigPowers A.gen) (embedded:HyperbolicallyEmbedded m P)
    (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (H:Subgroup G) {R:Nat} (qc:IsQuasiconvex m H R) (fre:FreeSub H) (c:G) (j:J) :
    ∃V:Subgroup G,H≤V ∧ (∃N,IsQuasiconvex m V N) ∧ FreeSub V ∧
      ∃rs:List G,∀p∈peripheralSubgroup P j,∃r∈rs,c*p*r⁻¹∈V := by
  classical
  let B := peripheralSubgroup P j
  let L := B.map (MulAut.conj c).toMonoidHom
  let Z := Subgroup.zpowers (⟨A.gen (A.base j),PeripheralQuasiconvex.generator_mem P sound j⟩:B)
  let _ : Group.IsVirtuallyCyclic B := ⟨⟨Z,inferInstance,PeripheralQuasiconvex.cyclic_index P sound j⟩⟩
  let bridge := B.equivMapOfInjective (MulAut.conj c).toMonoidHom (MulAut.conj c).injective
  let _ : Group.IsVirtuallyCyclic L := Group.IsVirtuallyCyclic.of_surjective bridge.toMonoidHom bridge.surjective
  obtain ⟨⟨Q,qj⟩,_⟩ := PeripheralQuasiconvex.peripheral_data m P sound big embedded j
  have mal (g) (out:g∉B) := Electric.almost_malnormal m P embedded j j g (fun _=>out)
  obtain ⟨V,hv,vq,vf,rs,cover⟩ := enlarge m C hyp H L qc
    (conjugate_subgroup m C hyp B qj c) fre (conjugate_malnormal B mal c)
  refine ⟨V,hv,vq,vf,rs.map (·*c),?_⟩
  intro p hp
  have inside : c*p*c⁻¹∈L := ⟨p,hp,rfl⟩
  obtain ⟨r,hr,mem⟩ := cover _ inside
  exact ⟨r*c,List.mem_map_of_mem hr,by simpa [mul_assoc] using mem⟩

#print axioms cover_peripheral
end WellNestedWordProblem.Geometry.Quasiconvex

import WellNestedWordProblem.RelativeSurfaceMaps.ReplacementDegrees
import WellNestedWordProblem.RelativeSurfaceMaps.ComponentEuler
import WellNestedWordProblem.RelativeSurfaceMaps.GlobalPeripheralCriterion

/-! The maps of the component pairs use the actual peripheral
stabilizers of the copied tree. Local irreducibility therefore
implies irreducibility relative to those maps' boundary words. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.Placement

open Function MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WellNestedWordProblem.BassSerre WNPlane.FreeFactors
open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut
open WellNestedWordProblem.RelativeSurfaceMaps.Relative WellNestedWordProblem.SurfaceGraph.Polygon
attribute [local instance] WNPlane.projectInstance

noncomputable section

variable {G V P : Type} [Group G] [MulAction G P] {t : Rooted V} {a : Action G V t}
variable {d : Domain a} {M : PartialMatching d} (B : Placement M)
variable (site : P → V) (move : ∀ (g : G) (p : P), site (g • p) = a.act g (site p))
variable (c : B.Components)

abbrev componentPeripheralAction : MulAction (B.ComponentGroup c) (B.ComponentPeripheral site move c) :=
  letI := vertexMulAction a
  letI := B.sheetAction
  Peripherals.inComponentAction site move B.frame B.frame_move B.keep B.lifted B.lifted_move c

def componentPeripheralSite (p : B.ComponentPeripheral site move c) : c :=
  letI := vertexMulAction a
  letI := B.sheetAction
  ⟨Peripherals.liftedPeripheralSite site move B.frame B.keep p.val, p.property⟩

theorem component_peripheral_site_move (g : B.ComponentGroup c) (p : B.ComponentPeripheral site move c) :
    letI := B.componentPeripheralAction site move c
    B.componentPeripheralSite site move c (g • p) =
      (B.componentTreeAction c).act g (B.componentPeripheralSite site move c p) := by
  let _ := vertexMulAction a
  let _ := B.sheetAction
  exact Subtype.ext (Peripherals.lifted_site_move site move B.frame B.frame_move B.keep g.val p.val)

abbrev peripheralFlag (p : B.ComponentPeripheral site move c) : P := p.val.val.2

theorem rim_generates_flag_stabilizer {I : Type} (target : I → G) (base : I → P)
    (target_stab : ∀ i, MulAction.stabilizer G (base i) = Subgroup.zpowers (target i))
    (rim : B.ComponentPeripheralOrbit site move c → B.ComponentGroup c) (f : Hom target rim)
    (incl : f.hom = (B.ComponentGroup c).subtype)
    (at_ : ∀ j, B.peripheralFlag site move c j.out = f.turn j • base (f.port j))
    (j : B.ComponentPeripheralOrbit site move c) :
    letI := B.componentPeripheralAction site move c
    MulAction.stabilizer (B.ComponentGroup c) j.out = Subgroup.zpowers (rim j) := by
  let _ := vertexMulAction a
  let _ := B.sheetAction
  let _ := B.componentPeripheralAction site move c
  have inject : Injective (B.peripheralFlag site move c) :=
    Peripherals.forget_injective site move B.frame B.keep B.lifted c
  let chosen := MulAction.stabilizer (B.ComponentGroup c) j.out
  let targetOrbit := Subgroup.zpowers (target (f.port j))
  let g := f.turn j
  have member (x : B.ComponentGroup c) :
      x ∈ chosen ↔ f.hom x ∈ targetOrbit.map (MulAut.conj g).toMonoidHom := by
    have equiv : B.peripheralFlag site move c (x • j.out) =
        (x : G) • B.peripheralFlag site move c j.out := rfl
    rw [incl]
    change x ∈ chosen ↔ (x : G) ∈ _
    have same : MulAction.stabilizer G (B.peripheralFlag site move c j.out) =
        targetOrbit.map (MulAut.conj g).toMonoidHom := by
      rw [at_, MulAction.stabilizer_smul_eq_stabilizer_map_conj, target_stab]
    rw [← same]
    change x • j.out = j.out ↔ (x : G) • B.peripheralFlag site move c j.out = _
    rw [← equiv, inject.eq_iff]
  have member' (x : B.ComponentGroup c) :
      x ∈ chosen ↔ g⁻¹ * f.hom x * g ∈ targetOrbit := by
    rw [member, Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
  apply le_antisymm
  · intro x m
    exact (f.essential j j x rfl ((member' x).mp m)).2
  · apply Subgroup.zpowers_le.mpr
    apply (member' (rim j)).mpr
    rw [f.reads]
    have head : signed (f.sign j) (target (f.port j)) ∈ targetOrbit := by
      cases f.sign j <;> simp only [signed]
      · exact targetOrbit.inv_mem (Subgroup.mem_zpowers _)
      · exact Subgroup.mem_zpowers _
    have reduction : g⁻¹ * (g * signed (f.sign j) (target (f.port j)) ^ f.degree j * g⁻¹) * g =
        signed (f.sign j) (target (f.port j)) ^ f.degree j := by group
    rw [reduction]
    exact targetOrbit.pow_mem head _

theorem rim_has_infinite_order {I : Type} (target : I → G)
    (target_live : ∀ i, ¬ IsOfFinOrder (target i))
    (rim : B.ComponentPeripheralOrbit site move c → B.ComponentGroup c) (f : Hom target rim)
    (degree : ∀ j, f.degree j = 1) (j : B.ComponentPeripheralOrbit site move c) :
    ¬ IsOfFinOrder (rim j) := by
  intro finite
  have small := f.faithful.isOfFinOrder_iff.mpr finite
  rw [f.reads, degree, pow_one] at small
  let conj := MulAut.conj (f.turn j)
  have inf_ : ¬ IsOfFinOrder (signed (f.sign j) (target (f.port j))) := by
    cases f.sign j <;> simpa [signed, isOfFinOrder_inv_iff] using target_live (f.port j)
  exact inf_ ((show Injective conj.toMonoidHom from conj.injective).isOfFinOrder_iff.mp small)

set_option maxHeartbeats 2000000 in
/-- From the local irreducibility conditions in the retained component,
obtain relative nonsplitting of the group pair encoded by its map. -/
theorem component_nonsplit [Finite (EdgeClass a)]
    [Finite (B.ComponentPeripheralOrbit site move c)] {E : Type} [Fintype E] [DecidableEq E]
    (basis : B.ComponentGroup c ≃* FreeGroup E) (no : NoInversion a)
    (cyclic : ∀ e : Edge t, ∃ z : Rim (a := a) e,
      (∀ h : Rim (a := a) e, ∃ n : ℤ, z ^ n = h) ∧ ¬ IsOfFinOrder (z : G))
    (e₀ : Upper (B.componentTree c))
    {I : Type} (target : I → G) (base : I → P)
    (target_stab : ∀ i, MulAction.stabilizer G (base i) = Subgroup.zpowers (target i))
    (target_live : ∀ i, ¬ IsOfFinOrder (target i))
    (rim : B.ComponentPeripheralOrbit site move c → B.ComponentGroup c) (f : Hom target rim)
    (incl : f.hom = (B.ComponentGroup c).subtype) (degree : ∀ j, f.degree j = 1)
    (at_ : ∀ j, B.peripheralFlag site move c j.out = f.turn j • base (f.port j))
    (non : ∀ v, Nonempty (VertexStar (B.componentTree c)
      (VertexPeripherals (B.componentPeripheralSite site move c)) v))
    (local_ :
      letI := B.componentPeripheralAction site move c
      letI := vertexPeripheralAction (B.componentTreeAction c) (B.componentPeripheralSite site move c)
        (B.component_peripheral_site_move site move c)
      ∀ v, LocalIrreducible (B.componentTreeAction c) (VertexPeripherals (B.componentPeripheralSite site move c)) v) :
    ¬ HasFreeSplitting (fun j => (basis (rim j)).toWord) := by
  classical
  let _ := B.finite_component_edges c no
  let _ := B.componentPeripheralAction site move c
  have generators (e : Upper (B.componentTree c)) :
      ∃ z : B.ComponentGroup c, Fix (B.componentTreeAction c) e.val ⊓
        Fix (B.componentTreeAction c) ((B.componentTree c).parent e.val) = Subgroup.zpowers z ∧
          ¬ IsOfFinOrder z := by
    obtain ⟨z, span, infinite⟩ := B.component_cyclic_generators c cyclic (downward e)
    refine ⟨z.val, le_antisymm ?_ (Subgroup.zpowers_le.mpr z.property), infinite⟩
    intro x hx
    obtain ⟨n, h⟩ := span ⟨x, hx⟩
    exact Subgroup.mem_zpowers_iff.mpr ⟨n, congrArg Subtype.val h⟩
  choose z edge infinite using generators
  rintro ⟨L, R, gl, gr, nl, nr, e, elliptic⟩
  apply global_peripheral_indecomposable (B.componentTreeAction c) (B.componentPeripheralSite site move c)
    (B.component_peripheral_site_move site move c) basis (B.component_no_inversion c no)
    (finite_edge_orbits_of_classes (B.componentTreeAction c)) e₀ z edge infinite rim
    (B.rim_generates_flag_stabilizer site move c target base target_stab rim f incl at_)
    (B.rim_has_infinite_order site move c target target_live rim f degree) non local_ (basis.trans e)
  intro j
  have read : WellNestedWordProblem.GraphPair.Whitehead.eval (basis (rim j)).toWord = basis (rim j) := by
    rw [← mk_eval]
    exact FreeGroup.mk_toWord
  simpa only [read, MulEquiv.trans_apply] using elliptic j

end

end WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.Placement

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.Placement.rim_generates_flag_stabilizer
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.Placement.component_nonsplit

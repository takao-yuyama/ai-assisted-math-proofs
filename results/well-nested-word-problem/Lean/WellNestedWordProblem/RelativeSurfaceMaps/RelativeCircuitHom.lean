import WellNestedWordProblem.RelativeSurfaceMaps.FirstPhaseCircuits
import WellNestedWordProblem.RelativeSurfaceMaps.SurfaceMaps

/-! The marked circuits in a projected graph give the injective map of
group pairs required by the relative surface model. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning
open WellNestedWordProblem.RelativeSurfaceMaps

variable {I E : Type} {w : Multiword I E} {H G : PeripheralGraph w}
variable (positive : ∀ i, 0 < (w i).length) (u : H.V)

/-- The loop class of a marked circuit, based by the specified physical path. -/
noncomputable def basedRim (j : H.FirstCircuits positive) {p : Word H.E'}
    (stem : Trace H.src H.dst u p (H.vertex (H.circuitStart positive j).val)) : H.loopGroup u :=
  H.basedCircuit u (H.circuitStart positive j).val (H.circuitLength positive j)
    (H.circuit_closes positive j) stem

theorem basedRim_reads (j : H.FirstCircuits positive) {p : Word H.E'}
    (stem : Trace H.src H.dst u p (H.vertex (H.circuitStart positive j).val)) :
    H.labelLoop u (basedRim positive u j stem) =
      H.readLabel p * (FreeGroup.mk (w j.1)) ^ H.circuitDegree positive j * (H.readLabel p)⁻¹ := by
  change FreeGroup.map H.label (value FreeGroup.of p *
    value FreeGroup.of (H.visitWord (H.circuitStart positive j).val (H.circuitLength positive j)) *
    (value FreeGroup.of p)⁻¹) = _
  simp only [map_mul,map_inv,H.map_readLabel,H.circuit_read]

namespace Projection

variable (P : H.Projection G) (folded : Folded G.src G.dst G.label)
variable (injective : Function.Injective (P.loopMap u))

include folded injective in
/-- A path between based occurrences of a common target peripheral subgroup
can join only the same marked circuit. If the basing path is fixed for each circuit,
the loop between the stems is then a power of its based rim. -/
theorem compare_rims (a b : H.FirstCircuits positive) {p q : Word H.E'}
    (enter : Trace H.src H.dst u p (H.vertex (H.circuitStart positive a).val))
    (leave : Trace H.src H.dst u q (H.vertex (H.circuitStart positive b).val))
    (agrees : a = b → p = q) (x : H.loopGroup u) (port : a.1 = b.1)
    (coset : (H.readLabel q)⁻¹ * H.labelLoop u x * H.readLabel p ∈
      Subgroup.zpowers (FreeGroup.mk (w b.1))) :
    a = b ∧ x ∈ Subgroup.zpowers (basedRim positive u b leave) := by
  obtain ⟨i,a⟩ := a
  obtain ⟨j,b⟩ := b
  change i = j at port
  subst j
  let s := H.circuitStart positive ⟨i,b⟩
  let t := H.circuitStart positive ⟨i,a⟩
  let word := FreeGroup.mk (w i)
  change _ ∈ Subgroup.zpowers word at coset
  obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp coset
  let r := ((H.lap i (positive i)) ^ k) s
  have back : H.readLabel q ∈ PathValues H.src H.dst H.label u (H.vertex s.val) :=
    ⟨q,leave,rfl⟩
  have forward : H.readLabel p ∈ PathValues H.src H.dst H.label u (H.vertex t.val) :=
    ⟨p,enter,rfl⟩
  have alongStems : word ^ k ∈ PathValues H.src H.dst H.label (H.vertex s.val) (H.vertex t.val) := by
    rw [hk]
    exact product_paths H.src H.dst H.label
      (product_paths H.src H.dst H.label (invert_path H.src H.dst H.label back) (H.labelLoop_path u x))
      forward
  have alongRim : word ^ k ∈ PathValues H.src H.dst H.label (H.vertex s.val) (H.vertex r.val) :=
    H.lap_path_zpow i (positive i) k s
  have endpoint := endpoint_eq_of_value folded (P.map_labelPath alongRim) (P.map_labelPath alongStems)
  have sameVertex : G.vertex (P.visitMap r.val) = G.vertex (P.visitMap t.val) :=
    (P.vertex r.val).symm.trans (endpoint.trans (P.vertex t.val))
  have samePhase : G.phase (P.visitMap r.val) = G.phase (P.visitMap t.val) :=
    (P.phase r.val).trans ((r.property.trans t.property.symm).trans (P.phase t.val).symm)
  have hit : r = t := Subtype.ext (P.visitMap.injective (G.separated sameVertex samePhase))
  obtain ⟨same,period⟩ := H.circuit_detects positive i b a k hit
  obtain ⟨m,hm⟩ := period
  have stemsEqual : p = q := agrees
    (congrArg (fun c => (⟨i,c⟩ : H.FirstCircuits positive)) same.symm)
  subst p
  subst a
  refine ⟨rfl, Subgroup.mem_zpowers_iff.mpr ⟨m,?_⟩⟩
  apply P.labelLoop_injective folded u injective
  rw [map_zpow,basedRim_reads]
  let turn := H.readLabel q
  have pow_eq : (word ^ H.circuitDegree positive ⟨i,b⟩) ^ m = word ^ k := by
    rw [hm,zpow_mul,zpow_natCast]
  calc
    (turn * word ^ H.circuitDegree positive ⟨i,b⟩ * turn⁻¹) ^ m =
        turn * (word ^ H.circuitDegree positive ⟨i,b⟩) ^ m * turn⁻¹ :=
      (map_zpow (MulAut.conj turn) (word ^ H.circuitDegree positive ⟨i,b⟩) m).symm
    _ = turn * word ^ k * turn⁻¹ := by rw [pow_eq]
    _ = turn * (turn⁻¹ * H.labelLoop u x * turn) * turn⁻¹ := by rw [hk]
    _ = H.labelLoop u x := by group

variable {J : Type} (mark : J → H.FirstCircuits positive)
variable (stems : J → Word H.E')
variable (walks : ∀ j, Trace H.src H.dst u (stems j) (H.vertex (H.circuitStart positive (mark j)).val))

/-- Any injectively indexed collection of these circuits in one connected
component gives a map on based groups and marked peripheral cosets. -/
noncomputable def relativeHom (unique : Function.Injective mark) :
    Relative.Hom (fun i => FreeGroup.mk (w i)) (fun j => basedRim positive u (mark j) (walks j)) where
  hom := H.labelLoop u
  faithful := P.labelLoop_injective folded u injective
  port j := (mark j).1
  degree j := H.circuitDegree positive (mark j)
  positive j := H.circuitDegree_pos positive (mark j)
  sign _ := true
  turn j := H.readLabel (stems j)
  reads j := basedRim_reads positive u (mark j) (walks j)
  essential a b x same coset := by
    obtain ⟨eq,period⟩ := P.compare_rims positive u folded injective (mark a) (mark b)
      (walks a) (walks b) (fun eq => congrArg stems (unique eq)) x same coset
    exact ⟨unique eq,period⟩

end Projection
end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.basedRim_reads
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Projection.compare_rims
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Projection.relativeHom

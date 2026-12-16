import WNSurfaceGraphIntermediateDeck
import WNSurfaceGraphPointedRows
import WNSurfaceGraphReturnFiber
import WNSurfaceGraphMaximumDegrees
namespace WellNestedWordProblem.GraphPair.Whitehead.Maximum
open WellNestedWordProblem.SurfaceGraph WellNestedWordProblem.SurfaceGraph.Ribbon WellNestedWordProblem.SurfaceGraph.Polygon Function
variable {I E:Type} [Fintype I] [Fintype E] {w:Multiword I E} (M:Realization w)

noncomputable abbrev forward := (system w).ordinary.cycles M.gluing
abbrev Station (j:I) (pos:0<(w j).length) := Stations (Sigma.fst (β:=fun t=>(system w).ordinary.Occupied M.count t)) (firstTag w j pos)
noncomputable def positiveLap (j:I) (pos:0<(w j).length) : Equiv.Perm (Station M j pos) :=
  lap (forward M) (cyclicNext w) Sigma.fst ((system w).ordinary.cycles_lift M.gluing) (firstTag w j pos) (w j).length (row_closes w j pos)

def sheet {j:I} {pos:0<(w j).length} (u:Station M j pos) : Vertices M.count:=u.val.2.val
theorem sheet_unique (j:I) (pos:0<(w j).length) : Function.Injective (sheet M (j:=j) (pos:=pos)) := by
  rintro ⟨⟨i,a⟩,h⟩ ⟨⟨k,b⟩,h'⟩ eq
  change i=firstTag w j pos at h; change k=firstTag w j pos at h'
  subst i; subst k
  exact Subtype.ext (congrArg (Sigma.mk _) (Subtype.ext eq))

theorem one_lap (j:I) (pos:0<(w j).length) (q:Station M j pos) :
    (system w).deck M.gluing (value FreeGroup.of (w j)) (sheet M (positiveLap M j pos q))=sheet M q := by
  have path:=(system w).deck_walk M.gluing (w j).length q.val
  have h:q.val.1=firstTag w j pos:=q.property
  have word: Ribbon.read (cyclicNext w) (fun t=>lit FreeGroup.of (cyclicDir w t)) q.val.1 (w j).length=value FreeGroup.of (w j) := by
    rw [h,pointed_read]
  have path': (system w).deck M.gluing (value FreeGroup.of (w j)) (((forward M)^[(w j).length] q.val).2.val)=q.val.2.val :=
    (congrArg (fun b:FreeGroup E=>(system w).deck M.gluing b (((forward M)^[(w j).length] q.val).2.val)) word.symm).trans path
  have step_: (positiveLap M j pos q).val=(forward M)^[(w j).length] q.val:=lap_val .. 
  exact (congrArg (fun v=>(system w).deck M.gluing (value FreeGroup.of (w j)) v.2.val) step_).trans path'

abbrev PeripheralOrbits (j:I) (pos:0<(w j).length) := Cycles (positiveLap M j pos).symm
noncomputable def elevationSite {j:I} {pos:0<(w j).length} (c:PeripheralOrbits M j pos) := sheet M (base _ c)
noncomputable def elevationDegree {j:I} {pos:0<(w j).length} (c:PeripheralOrbits M j pos) := clock (positiveLap M j pos).symm c

theorem port_detection (j:I) (pos:0<(w j).length) (u v:PeripheralOrbits M j pos) (z:ℤ)
    (eq:(system w).deck M.gluing ((value FreeGroup.of (w j))^z) (elevationSite M u)=elevationSite M v) :
    u=v ∧ (elevationDegree M v:ℤ)∣z := by
  rw [map_zpow] at eq
  exact lap_detects (forward M) (cyclicNext w) Sigma.fst ((system w).ordinary.cycles_lift M.gluing) (firstTag w j pos)
    (w j).length (row_closes w j pos) _ (sheet M) (sheet_unique M j pos) (one_lap M j pos) u v z eq

#print axioms port_detection
end WellNestedWordProblem.GraphPair.Whitehead.Maximum

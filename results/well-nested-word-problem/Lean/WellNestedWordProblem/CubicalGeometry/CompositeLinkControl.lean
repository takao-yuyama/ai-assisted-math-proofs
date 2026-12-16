import WellNestedWordProblem.CubicalGeometry.CliqueUniqueness
import WellNestedWordProblem.CubicalGeometry.OrbitPolygonLifts

namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter
open WellNestedWordProblem.CubicalGeometry.Depth WellNestedWordProblem.CubicalGeometry.LinkProducts Classical
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {seeds:List (Set G)} {ev:T→G}

theorem frame_control (m:Marking ev) (disc:Discrete seeds) (L:LocalFamily seeds) (k:Nat):
    ∃B:Nat,∀{Q:Type} [Group Q] (π:G→*Q),
      LiftProducts m (fun i:L.cells=>pointGroup i.val) π (fun _=>⊤) 9 B →
      PolygonsLift ((germSystem disc).level k).graph π.ker 3:=by
  let t:=(ActionGraph.Coordinates.base (germSystem disc)).iterate k
  obtain ⟨R,edges⟩:=frame_edges disc L t
  obtain ⟨B,all_⟩:=polygon_control m _ R edges (frame_model disc L t) 3
  exact ⟨B,fun π=>all_ π (fun _=>⊤)⟩

/-- A single finite product bound suffices for the full flag and
uniqueness conditions, regardless of the number of group fillings
used to reach the final quotient. -/
theorem flag_control (m:Marking ev) (disc:Discrete seeds) (L:LocalFamily seeds):
    ∃B:Nat,∀{Q:Type} [Group Q] (π:G→*Q),
      LiftProducts m (fun i:L.cells=>pointGroup i.val) π (fun _=>⊤) 9 B →
      OrbitLinkFlag seeds disc π.ker ∧ ∀n,(germSystem disc).UniqueClique π.ker n:=by
  classical
  let A:=germSystem disc
  obtain ⟨D,bound⟩:=clique_bound disc L
  choose b lifts using frame_control m disc L
  refine ⟨(Finset.range (D+1)).sup b,?_⟩
  intro Q _ π prod
  have all_ (j:Nat) (hj:j≤D):PolygonsLift (A.level j).graph π.ker 3:=
    lifts j π (prod.mono le_rfl (Finset.le_sup (f:=b) (Finset.mem_range.mpr (by omega))))
  constructor
  · apply flag_from_lifted_germs disc π.ker
    apply A.all_orbit_cliques π.ker D bound
    intro k hk
    exact A.lift_all π.ker k (fun j hj=>all_ j (by omega))
  · intro n a b ha hb rel
    exact A.unique_all π.ker n (fun j hj=>all_ j ((Nat.le_of_lt hj).trans (bound n a ha))) a b ha hb rel

#print axioms flag_control
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

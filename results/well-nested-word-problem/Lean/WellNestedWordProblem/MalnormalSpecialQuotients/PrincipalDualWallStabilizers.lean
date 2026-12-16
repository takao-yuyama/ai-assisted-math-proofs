import WellNestedWordProblem.MalnormalSpecialQuotients.PrincipalDualBanks
import WellNestedWordProblem.MalnormalSpecialQuotients.ConvexOrbitStabilizer
import WellNestedWordProblem.CubicalGeometry.FilledWordMarking

/-! A wall in a proper principal dual action has a
quasiconvex oriented stabilizer. Cocompactness on its bank
comes from the finite orbit list of oriented edges. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.Hull WellNestedWordProblem.MalnormalSpecialQuotients.WallChambers
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup
set_option maxHeartbeats 3400000
noncomputable section

variable {A : Type} [GroupLaw A] {seeds : List (Set A)}
variable (disc : Discrete seeds)
local instance instMulActionOrientedWalls_wNMSQTPrincipalDualWallStabilizers : MulAction A (OrientedWalls seeds) := orientedWallAction seeds
local notation "D" => (regionDistance (principal seeds 1))

theorem principal_wall_bank_orbits (L : LocalFamily seeds) (w : OrientedWalls seeds) :
    letI := vertexAction disc
    HasOrbitBank (MulAction.stabilizer A w) (orientedDualBank (seeds:=seeds) w.val) := by
  let _ := vertexAction disc
  let _ := germAction disc
  obtain ⟨R,meet,_⟩ := germ_orbits disc L
  have all : HasOrbitBank (⊤ : Subgroup A) (Set.univ : Set (Germ seeds)) := by
    refine ⟨R,inferInstance,fun r=>r.val,Set.Subset.antisymm (Set.subset_univ _) ?_⟩
    intro e _
    obtain ⟨g,hit⟩ := meet e
    exact ⟨⟨g • e,hit⟩,⟨g⁻¹,Subgroup.mem_top _⟩,inv_smul_smul g e⟩
  let wall (e : Germ seeds) := edgeWall e.edge
  have moves (g : A) (e : Germ seeds) : wall (g • e)=g • wall e :=
    edge_wall_through_translation disc g e.edge
  have result := equivariant_image_orbit_bank (MalnormalSpecialQuotients.equivariant_fiber_orbit_bank all wall moves w)
    (Germ.base (seeds:=seeds)) (fun _ _=>rfl)
  convert result using 2
  ext x
  constructor
  · rintro ⟨y,e,read⟩
    exact ⟨⟨x,y,e⟩,Subtype.ext read,rfl⟩
  · rintro ⟨e,h,rfl⟩
    exact ⟨e.tip,e.edge,congrArg Subtype.val h⟩

theorem principal_dual_finite_neighbors (L : LocalFamily seeds)
    (stabs : letI := vertexAction disc; ∀ x : Vertices seeds, Finite (MulAction.stabilizer A x))
    (x : Vertices seeds) :
    {y : Vertices seeds | (dualGraph seeds).Adj x.val y.val}.Finite := by
  let _ := vertexAction disc
  obtain ⟨R,_,edges⟩ := finite_vertex_and_edge_orbit_pool disc L
  exact WellNestedWordProblem.CubicalGeometry.LinkOrbit.finite_neighbors (principalGrading seeds).walkGraph (R ×ˢ R) (fun u v e=>by
    obtain ⟨g,gu,gv⟩ := edges u v e
    exact ⟨g,Finset.mem_product.mpr ⟨gu,gv⟩⟩) x (stabs x)

theorem principal_metric_action_proper (L : LocalFamily seeds)
    (stabs : letI := vertexAction disc; ∀ x : Vertices seeds, Finite (MulAction.stabilizer A x)) :
    letI := vertexAction disc
    ∀ (x : Vertices seeds) (r : ℕ), {g : A | (D).d x (g • x) ≤ r}.Finite := by
  let _ := vertexAction disc
  let X := (principalGrading seeds).walkGraph
  have localFinite (x : Vertices seeds) : {y | X.Adj x y}.Finite :=
    principal_dual_finite_neighbors disc L stabs x
  have into (x y : Vertices seeds) (r : ℕ) (close : (D).d x y ≤ r) : y∈WellNestedWordProblem.CubicalGeometry.LinkOrbit.ball X x r := by
    obtain ⟨p,first,last,len⟩ := region_geodesic (principal seeds 1) x y
    let v (i : ℕ) : Vertices seeds := p.v i
    have walk (i : ℕ) (hi : i ≤ p.n) : ∃ q : X.Walk x (v i),q.length=i := by
      induction i with
      | zero =>
        have start : v 0=x := first
        rw [start]
        exact ⟨.nil,rfl⟩
      | succ i ih =>
        obtain ⟨q,qlen⟩ := ih (Nat.le_of_succ_le hi)
        have step : X.Adj (v i) (v (i+1)) := by
          change (dualGraph seeds).Adj (p.v i).val (p.v (i+1)).val
          apply SimpleGraph.dist_eq_one_iff_adj.mp
          change (D).d (p.v i) (p.v (i+1))=1
          rw [p.iso _ _ (by omega) hi]
          omega
        let unit : X.Walk (v i) (v (i+1)) := .cons step .nil
        refine ⟨q.append unit,(SimpleGraph.Walk.length_append ..).trans ?_⟩
        exact congrArg (·+1) qlen
    obtain ⟨q,lenQ⟩ := walk p.n le_rfl
    have finish : v p.n=y := last
    refine ⟨finish ▸ q,?_⟩
    have qr : q.length≤r := (lenQ.trans len).trans_le close
    cases finish
    exact qr
  intro x r
  let _ := (WellNestedWordProblem.CubicalGeometry.LinkOrbit.finite_ball X localFinite x r).fintype
  apply (Set.finite_iUnion (fun y : WellNestedWordProblem.CubicalGeometry.LinkOrbit.ball X x r =>
    WellNestedWordProblem.CubicalGeometry.LinkOrbit.finite_transporters x y.val (stabs x))).subset
  intro g hg
  exact Set.mem_iUnion.mpr ⟨⟨g • x,into x (g • x) r hg⟩,rfl⟩

theorem principal_wall_bank_stable (w : OrientedWalls seeds) :
    letI := vertexAction disc
    ∀ g ∈ MulAction.stabilizer A w,g • orientedDualBank (seeds:=seeds) w.val=orientedDualBank (seeds:=seeds) w.val := by
  let _ := vertexAction disc
  intro g hg
  have takes (g : A) (read : g • w=w) {x : Vertices seeds} (h : x∈orientedDualBank w.val) :
      g • x∈orientedDualBank w.val := by
    obtain ⟨y,e,side⟩ := h
    have move := edge_wall_through_translation disc g e
    have reads : edgeWall e=w := Subtype.ext side
    rw [reads,read] at move
    exact ⟨g • y,translate_edge g e,congrArg Subtype.val move⟩
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact takes g hg hy
  · intro hx
    have inv : g⁻¹ • w=w := (MulAction.stabilizer A w).inv_mem hg
    exact ⟨g⁻¹ • x,takes g⁻¹ inv hx,smul_inv_smul g x⟩

include disc in
theorem principal_wall_bank_nonempty_of_proper_halfspace (w : OrientedWalls seeds)
    (side : w.val.Nonempty) (opposite : w.valᶜ.Nonempty) :
    (orientedDualBank (seeds:=seeds) w.val).Nonempty := by
  obtain ⟨a,ha⟩ := side
  obtain ⟨b,hb⟩ := opposite
  let x : Vertices seeds := ⟨principal seeds a,principal_reachable disc 1 a⟩
  let y : Vertices seeds := ⟨principal seeds b,principal_reachable disc 1 b⟩
  obtain ⟨p,first,last,_⟩ := region_geodesic (principal seeds 1) x y
  have across : ¬(w.val∈p.first.val.chosen ↔ w.val∈p.last.val.chosen) := by
    rw [first,last]
    intro read
    exact hb ((read).mp ⟨w.property,ha⟩).2
  obtain ⟨i,_,z,e,op⟩ := hits_wall (principal seeds 1) p across
  by_cases hi : w.val∈(p.v i).val.chosen
  · have no : w.val∉z.val.chosen := fun hz=>op ⟨fun _=>hz,fun _=>hi⟩
    exact ⟨p.v i,z,e,discarded_of_difference e hi no⟩
  · have yes : w.val∈z.val.chosen := by by_contra no; exact op ⟨fun h=>(hi h).elim,fun h=>(no h).elim⟩
    exact ⟨z,p.v i,e.symm,discarded_of_difference e.symm yes hi⟩

theorem principal_wall_stabilizers_quasiconvex {T : Type} {ev : T → A}
    (m : Marking ev) (C : ℕ) (hyper : Rips.FourPoint (wordDistance m) C)
    (L : LocalFamily seeds)
    (stabs : letI := vertexAction disc; ∀ x : Vertices seeds, Finite (MulAction.stabilizer A x))
    (w : OrientedWalls seeds) :
    ∃ R, IsQuasiconvex m (MulAction.stabilizer A w) R := by
  let _ := vertexAction disc
  let H := MulAction.stabilizer A w
  by_cases inhabited : (orientedDualBank (seeds:=seeds) w.val).Nonempty
  · obtain ⟨x,hx⟩ := inhabited
    have isometric (g : A) (u v : Vertices seeds) :
        (D).d (g • u) (g • v)=(D).d u v :=
      translated_distance g (u.property.symm.trans v.property)
    have left := MullerSchupp.CenterGeometry.dist_translate m.norm
    obtain ⟨factor,lip⟩ := orbit_lipschitz_of_finite_unit_ball x (OrdinaryHyperbolicity.geodesic m)
      isometric left (marked_unit_ball_finite m)
    exact convex_cocompact_carrier_group_quasiconvex (V:=Vertices seeds) C hyper (region_geodesic (principal seeds 1))
      _ (oriented_dual_bank_convex w.val) x hx H (principal_wall_bank_stable disc w)
      (principal_wall_bank_orbits disc L w) isometric left (principal_metric_action_proper disc L stabs x)
      factor lip
  · have all : w.val=∅ ∨ w.val=Set.univ := by
      by_cases side : w.val.Nonempty
      · right
        apply Set.eq_univ_of_forall
        intro a
        by_contra no
        exact inhabited (principal_wall_bank_nonempty_of_proper_halfspace disc w side ⟨a,no⟩)
      · exact .inl (Set.not_nonempty_iff_eq_empty.mp side)
    have every (g : A) : g∈H := by
      apply MulAction.mem_stabilizer_iff.mpr
      apply Subtype.ext
      change shifted g w.val=w.val
      rcases all with h|h <;> rw [h] <;> rfl
    exact ⟨0,fun p _ _ i _=>⟨p.v i,every _,by rw [(wordDistance m).refl]⟩⟩

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.principal_wall_stabilizers_quasiconvex

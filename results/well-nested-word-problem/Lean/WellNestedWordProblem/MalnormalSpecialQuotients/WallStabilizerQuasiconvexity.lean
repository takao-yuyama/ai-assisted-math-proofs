import WellNestedWordProblem.MalnormalSpecialQuotients.UniformWallEdgeTransfer
import WellNestedWordProblem.MalnormalSpecialQuotients.UniqueOrbitRepresentatives
import WellNestedWordProblem.MalnormalSpecialQuotients.WallEdgeOrbitBanks

/-! Extend the local quasiconvexity of wall stabilizers over
the support subtree. The only orbit inputs are those of the
actual wall germs and their matches. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open SimpleGraph WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Transverse WellNestedWordProblem.Geometry.Quasiconvex
open WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G T V : Type} [GroupLaw G] [MulAction G V] {ev : T → G} {X : SimpleGraph V}
variable {W U : V → Type} (F : WallMatches X W)
variable (A : WallSideCharts (P:=U) F) (D : GroupWallCharts (G:=G) F A)
variable (moves : ∀ (g : G) {x y : V},X.Adj x y → X.Adj (g • x) (g • y))
variable (m : Marking ev)

set_option maxHeartbeats 900000 in
theorem tree_supported_subgroup_quasiconvex_of_local_pieces
    (tree : X.IsTree) (safe : WithoutInversions G X)
    (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
    (e : X.Dart) (one : ∀ d : X.Dart,(edgeTransporters moves e d).Nonempty)
    (Q : ℕ) (edgeQC : SetConvex (wordDistance m) (edgeGroup G e.fst e.snd : Set G) Q)
    (almost : ∀ g∉edgeGroup G e.fst e.snd,
      Finite (edgeGroup G e.fst e.snd ⊓ (edgeGroup G e.fst e.snd).map (MulAut.conj g).toMonoidHom : Subgroup G))
    (H : Subgroup G) (S : Set V) (v₀ : V) (inS : v₀∈S)
    (vertexBank : HasOrbitBank H S)
    (edgeBank : letI := treeDartAction (G:=G) moves
      HasOrbitBank H {d : X.Dart | d.fst∈S ∧ d.snd∈S})
    (paths : ∀ x∈S,∀ y∈S,∃ p : X.Walk x y,p.IsPath ∧ ∀ z∈p.support,z∈S)
    (localQC : ∀ v∈S,∃ R,SetConvex (wordDistance m)
      ((H⊓MulAction.stabilizer G v : Subgroup G) : Set G) R) :
    ∃ R,IsQuasiconvex m H R := by
  classical
  let _ : MulAction G G := {smul := (· * ·),one_smul := one_mul,mul_smul := mul_assoc}
  let dist := wordDistance m
  have iso (g x y : G) : dist.d (g • x) (g • y)=dist.d x y :=
    MullerSchupp.CenterGeometry.dist_translate m.norm g x y
  have proper (x : G) (r : ℕ) : {y : G | dist.d y x≤r}.Finite := by
    apply (MullerSchupp.Treewidth.finiteBall m x r).toFinset.finite_toSet.subset
    intro y hy
    apply List.mem_toFinset.mpr
    apply MullerSchupp.Treewidth.contains_ball m x y r
    exact (dist.symm x y).le.trans hy
  obtain ⟨I,fin,r,read,disjoint⟩ := orbit_bank_with_distinct_orbits vertexBank
  let _ : Finite I := fin
  let anchor (_ : I) : G := 1
  let P := vertexGroupPiece H r anchor
  have reps (i : I) : r i∈S := read ▸ (show r i∈orbitBank H r from ⟨i,1,one_smul _ _⟩)
  have covers {v : V} (hv : v∈S) : ∃ (i : I) (h : H),h.val • r i=v := by
    change v∈orbitBank H r
    rw [read]
    exact hv
  have hasPoints (v : V) (hv : v∈S) : (P v).Nonempty := by
    obtain ⟨i,h,eq⟩ := covers hv
    exact ⟨h.val*anchor i,i,h,eq,rfl⟩
  have banks (v : V) (hv : v∈S) : HasOrbitBank (H⊓MulAction.stabilizer G v) (P v) := by
    obtain ⟨i,h,rfl⟩ := covers hv
    exact vertex_group_piece_orbit_bank H r anchor disjoint i h
  obtain ⟨K,uniform⟩ := uniform_vertex_group_piece_quasiconvexity H r anchor disjoint m C hyp (fun i=>localQC _ (reps i))
  obtain ⟨R,nearby⟩ := uniform_vertex_group_piece_nearness H r anchor m
  have equiv := vertex_group_piece_equivariant H r anchor
  obtain ⟨thickness,start,meets⟩ := uniform_thickening_hits_incident_transporters moves m e one H S P v₀ inS
    equiv hasPoints edgeBank
  let P' (v : V) := Superconvex.neighborhood dist (P v) thickness
  let K' := K+4*thickness+C
  have moves' := thickened_piece_equivariant m H P thickness equiv
  have bank' (v : V) (hv : v∈S) := orbit_bank_for_metric_neighborhood iso proper (banks v hv) thickness
  have points' (v : V) (hv : v∈S) : (P' v).Nonempty := by
    obtain ⟨x,hx⟩ := hasPoints v hv
    exact ⟨x,x,hx,(dist.refl x).le.trans (Nat.zero_le _)⟩
  obtain ⟨J,transfer⟩ := uniform_coarse_transfer_across_wall_edges moves m safe e one H S P'
    moves' bank' points' edgeBank (Q+6*C+1+K')
  obtain ⟨B,overlap⟩ := uniform_coarse_overlaps_of_edge_transporters moves safe e m (Q+12*C+Q+1) one almost
  have lo (h : G) (hh : h∈H) : h • v₀∈S := by
    obtain ⟨i,k,eq⟩ := covers inS
    rw [←read]
    exact ⟨i,⟨h,hh⟩*k,by change (h*k.val) • r i=h • v₀;rw [mul_smul,eq]⟩
  have starts (h : G) (hh : h∈H) : h • v₀∈S ∧ h∈P' (h • v₀) := by
    refine ⟨lo h hh,?_⟩
    simpa only [mul_one] using (moves' ⟨h,hh⟩ v₀ 1).mpr start
  have piece (v : V) (hv : v∈S) : SetConvex dist (P' v) K' := by
    obtain ⟨i,h,rfl⟩ := covers hv
    exact thickened_piece_quasiconvexity m C K thickness hyp (uniform i h)
  have close (v : V) (_ : v∈S) (x : G) (hx : x∈P' v) : NearSet dist H x (thickness+R) := by
    obtain ⟨y,hy,dy⟩ := hx
    exact near_set_of_near_point dy (nearby v y hy)
  exact quasiconvex_group_near_pieces_on_tree_path moves tree m C Q K' B J (thickness+R) hyp v₀ e one H S P'
    starts paths piece (uniform_quasiconvexity_of_edge_transporters moves safe e m Q edgeQC one)
    overlap meets transfer close

set_option maxHeartbeats 900000 in
theorem wall_stabilizer_quasiconvex_of_local_stabilizers
    (tree : X.IsTree) (safe : WithoutInversions G X)
    (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
    (treeMoves : ∀ g v,(D.chart g).treeMap v=g • v)
    (e : X.Dart) (one : ∀ d : X.Dart,(edgeTransporters moves e d).Nonempty)
    (Q : ℕ) (edgeQC : SetConvex (wordDistance m) (edgeGroup G e.fst e.snd : Set G) Q)
    (almost : ∀ g∉edgeGroup G e.fst e.snd,
      Finite (edgeGroup G e.fst e.snd ⊓ (edgeGroup G e.fst e.snd).map (MulAut.conj g).toMonoidHom : Subgroup G))
    (finiteGerms : letI := assembledWallGermAction F A D
      HasOrbitBank (⊤ : Subgroup G) (Set.univ : Set (Σ v,W v)))
    (finiteMatches : letI := assembledMatchAction F A D
      HasOrbitBank (⊤ : Subgroup G) (Set.univ : Set (MatchingGerms F)))
    (w : GlobalWall F)
    (localQC : letI := assembledWallGermAction F A D
      ∀ x : Σ v,W v, F.globalWall x.1 x.2=w →
        ∃ R,SetConvex (wordDistance m) (MulAction.stabilizer G x : Set G) R) :
    letI := assembledWallAction F A D
    ∃ R,IsQuasiconvex m (MulAction.stabilizer G w) R := by
  let _ := assembledWallAction F A D
  let _ := assembledWallGermAction F A D
  let S := wallVertices F w
  let H := MulAction.stabilizer G w
  obtain ⟨base,b⟩ := Quotient.exists_rep w
  have inS : base.1∈S := ⟨base.2,b⟩
  have vertexBank := wall_vertices_have_stabilizer_orbit_bank F A D treeMoves finiteGerms w
  have edgeBank := wall_edges_have_stabilizer_orbit_bank F A D tree moves treeMoves finiteMatches w
  refine tree_supported_subgroup_quasiconvex_of_local_pieces moves m tree safe C hyp e one Q edgeQC almost
    H S base.1 inS vertexBank edgeBank (wall_vertices_have_paths F w) ?_
  rintro v ⟨y,eq⟩
  have qc := localQC ⟨v,y⟩ eq
  have same := wall_germ_stabilizer_eq_local_intersection F A D tree treeMoves ⟨v,y⟩
  rwa [same,eq,inf_comm] at qc

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.wall_stabilizer_quasiconvex_of_local_stabilizers

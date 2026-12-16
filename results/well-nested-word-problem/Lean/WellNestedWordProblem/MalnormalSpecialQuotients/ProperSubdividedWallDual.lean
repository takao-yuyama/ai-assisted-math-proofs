import WellNestedWordProblem.MalnormalSpecialQuotients.SubdivisionTransverseWalls

/-! Subdivided wall charts with proper local separation give a
proper principal dual. For quasiconvexity one uses the original
edge orbit and the support compressed to its primary vertices. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.Subdivision

open SimpleGraph WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.Walls.CubicalCenter
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Transverse WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G T V : Type} [GroupLaw G] [MulAction G V] {ev : T→G} {X : SimpleGraph V}
variable (tree : X.IsTree) (o : V) (mv : WNPlane.TreeAction.Preserves G X)
variable {W U : Node tree o→Type} (F : WallMatches (graph tree o) W)
variable (A : WallSideCharts (P:=U) F) (B : GroupWallCharts (G:=G) F A)
local notation "Y" => graph tree o

private theorem assembled_subdivided_wall_stabilizer (m : Marking ev)
    (safe : WithoutInversions G X) (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
    (e : X.Dart) (one : ∀ x y,X.Adj x y → Cross G e.fst e.snd x y)
    (Q : ℕ) (edgeQC : SetConvex (wordDistance m) (edgeGroup G e.fst e.snd : Set G) Q)
    (almost : ∀ g∉edgeGroup G e.fst e.snd,
      Finite (edgeGroup G e.fst e.snd ⊓ (edgeGroup G e.fst e.snd).map (MulAut.conj g).toMonoidHom : Subgroup G))
    (treeMoves : letI := action tree o mv; ∀ g v,(B.chart g).treeMap v=g • v)
    (germs : letI := assembledWallGermAction F A B
      HasOrbitBank (⊤ : Subgroup G) (Set.univ : Set (Σ v,W v)))
    (localQC : letI := assembledWallGermAction F A B
      ∀ x : Σ v,W v,∃ R,SetConvex (wordDistance m) (MulAction.stabilizer G x : Set G) R)
    (w : GlobalWall F) :
    letI := assembledWallAction F A B
    ∃ R,SetConvex (wordDistance m) (MulAction.stabilizer G w : Set G) R := by
  let _ := action tree o mv
  let _ := assembledWallAction F A B
  let _ := assembledWallGermAction F A B
  let H := MulAction.stabilizer G w
  obtain ⟨base,b⟩ := Quotient.exists_rep w
  have live : (wallVertices F w).Nonempty := ⟨base.1,base.2,b⟩
  refine subgroup_supported_in_subdivision_is_quasiconvex tree o mv m safe C hyp
    e (one_edge_transporters_nonempty mv e one) Q edgeQC almost H _ live
    (wall_vertices_have_stabilizer_orbit_bank F A B treeMoves germs w)
    (wall_vertices_have_paths F w) ?_
  rintro v ⟨p,read⟩
  have same := wall_germ_stabilizer_eq_local_intersection F A B (is_tree tree o) treeMoves ⟨v,p⟩
  have known := localQC ⟨v,p⟩
  rwa [same,read,inf_comm] at known

private theorem subdivided_edge_stabilizer_quasiconvex (m : Marking ev)
    (safe : WithoutInversions G X) (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
    (e : X.Dart) (one : ∀ x y,X.Adj x y→Cross G e.fst e.snd x y)
    (Q : ℕ) (edgeQC : SetConvex (wordDistance m) (edgeGroup G e.fst e.snd : Set G) Q)
    (d : (Y).Dart) :
    letI := action tree o mv
    ∃ R,SetConvex (wordDistance m) (edgeGroup G d.fst d.snd : Set G) R := by
  let _ := action tree o mv
  have original (a : X.Dart) : ∃ R,SetConvex (wordDistance m) (edgeGroup G a.fst a.snd : Set G) R := by
    obtain ⟨g,h|h⟩ := one a.fst a.snd a.adj
    · have eq : edgeGroup G a.fst a.snd=(edgeGroup G e.fst e.snd).map (MulAut.conj g).toMonoidHom := by
        rw [←h.1,←h.2,edge_group_translate]
      rw [eq]
      exact WellNestedWordProblem.CubicalGeometry.Depth.conjugate_convex m C hyp _ g edgeQC
    · have eq : edgeGroup G a.fst a.snd=(edgeGroup G e.fst e.snd).map (MulAut.conj g).toMonoidHom := by
        rw [←h.2,←h.1,edge_group_translate,show edgeGroup G e.snd e.fst=edgeGroup G e.fst e.snd from inf_comm ..]
      rw [eq]
      exact WellNestedWordProblem.CubicalGeometry.Depth.conjugate_convex m C hyp _ g edgeQC
  obtain ⟨a,rfl|rfl⟩ := subdivision_darts_are_halves tree o d
  · rw [first_half_dart_stabilizer tree o mv safe a]
    exact original a
  · change ∃ R,SetConvex (wordDistance m)
      ((MulAction.stabilizer G (firstHalfDart tree o a).snd⊓
        MulAction.stabilizer G (firstHalfDart tree o a).fst : Subgroup G) : Set G) R
    rw [inf_comm]
    change ∃ R,SetConvex (wordDistance m) (edgeGroup G (firstHalfDart tree o a).fst (firstHalfDart tree o a).snd : Set G) R
    rw [first_half_dart_stabilizer tree o mv safe a]
    exact original a

set_option maxHeartbeats 1500000 in
theorem proper_dual_of_subdivided_wall_charts
    (safe : WithoutInversions G X) (base : Σ v,U v) (m : Marking ev)
    (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
    (treeMoves : letI := action tree o mv; ∀ g v,(B.chart g).treeMap v=g • v)
    (e : X.Dart) (one : ∀ x y,X.Adj x y → Cross G e.fst e.snd x y)
    (Q : ℕ) (edgeQC : SetConvex (wordDistance m) (edgeGroup G e.fst e.snd : Set G) Q)
    (almost : ∀ g∉edgeGroup G e.fst e.snd,
      Finite (edgeGroup G e.fst e.snd ⊓ (edgeGroup G e.fst e.snd).map (MulAut.conj g).toMonoidHom : Subgroup G))
    (germs : letI := assembledWallGermAction F A B
      HasOrbitBank (⊤ : Subgroup G) (Set.univ : Set (Σ v,W v)))
    (localQC : letI := assembledWallGermAction F A B
      ∀ x : Σ v,W v,∃ R,SetConvex (wordDistance m) (MulAction.stabilizer G x : Set G) R)
    (inhabited : ∀ v,Nonempty (U v))
    (localFinite : ∀ v (x y : U v),{w : W v | A.sign v w x≠A.sign v w y}.Finite)
    (proper : ∀ (x : Σ v,U v) r,
      {g : G | ∃ fixed : (B.chart g).treeMap x.1=x.1,
        {w : W x.1 | A.sign x.1 w x.2≠A.sign x.1 w (fixed ▸ (B.chart g).siteMap x.1 x.2)}.ncard≤r}.Finite) :
    letI := action tree o mv
    ∃ s : List (Set G),∃ _ : Discrete s,
      Nonempty (LocalFamily s) ∧ (∀ c : Finset (Orientation s),Good c → Finite (stabilizer c)) ∧
        (∀ d : (Y).Dart,transverseTrace (fun g : G=>g • base.1) d∈orbits s) := by
  classical
  let _ := action tree o mv
  let _ := assembledWallGermAction F A B
  let _ := assembledWallAction F A B
  let _ := assembledSiteAction F A B
  let _ := treeDartAction (G:=G) (preserves tree o mv)
  let _ := joinedTreeWallAction (preserves tree o mv) F A B
  have germBank := germs
  obtain ⟨I,fin,r,view⟩ := germs
  let _ : Finite I := fin
  let _ : Fintype I := Fintype.ofFinite I
  let label (x : Σ v,W v) := F.globalWall x.1 x.2
  let reps := (Finset.univ : Finset I).toList.map (label ∘ r)
  have cover (w : GlobalWall F) :
      ∃ u∈reps,∃ g : G,w=globalWallChartMap F A (B.chart g) u := by
    obtain ⟨x,rfl⟩ := Quotient.exists_rep w
    have belongs : x∈orbitBank (⊤ : Subgroup G) r := view.symm ▸ Set.mem_univ x
    obtain ⟨i,g,rfl⟩ := belongs
    exact ⟨label (r i),List.mem_map.mpr ⟨i,by simp,rfl⟩,g.val,rfl⟩
  have joinedQC (u : GlobalWall F ⊕ (Y).Dart) :
      ∃ R,SetConvex (wordDistance m) (MulAction.stabilizer G u : Set G) R := by
    cases u with
    | inl w =>
      have eq : MulAction.stabilizer G (Sum.inl (β:=(Y).Dart) w)=MulAction.stabilizer G w := by
        ext h
        exact Sum.inl_injective.eq_iff
      rw [eq]
      exact assembled_subdivided_wall_stabilizer tree o mv F A B m safe C hyp e one Q edgeQC almost treeMoves germBank localQC w
    | inr d =>
      have actual : MulAction.stabilizer G (Sum.inr (α:=GlobalWall F) d)=edgeGroup G d.fst d.snd := by
        ext h
        change Sum.inr (α:=GlobalWall F) (translateTreeDart (preserves tree o mv) h d)=Sum.inr d ↔ _
        rw [Sum.inr_injective.eq_iff]
        exact ⟨fun eq=>⟨congrArg (fun e : (Y).Dart=>e.fst) eq,congrArg (fun e : (Y).Dart=>e.snd) eq⟩,
          fun ⟨l,r⟩=>Dart.ext _ _ (Prod.ext l r)⟩
      rw [actual]
      exact subdivided_edge_stabilizer_quasiconvex tree o mv m safe C hyp e one Q edgeQC d
  let s := reps.map (Sum.inl (β:=(Y).Dart)) ++ (halfDartRepresentatives tree o e).map (Sum.inr (α:=GlobalWall F))
  obtain ⟨R,convex⟩ := all_seed_sides_quasiconvex_of_wall_stabilizers m (joinedTreeWallSide F A (is_tree tree o)) base
    (joined_tree_walls_equivariant (preserves tree o mv) F A B (is_tree tree o) treeMoves)
    s C hyp (fun u _=>joinedQC u) (joined_tree_wall_separators_finite F A (is_tree tree o) localFinite)
  exact proper_joined_tree_wall_seeds (preserves tree o mv) F A B (is_tree tree o) base reps cover
    (halfDartRepresentatives tree o e) (subdivision_darts_have_four_representatives tree o mv e one)
    treeMoves inhabited (subdivision_action_isometric tree o mv) (subdivision_types tree o mv) localFinite proper m C R hyp convex

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.Subdivision

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.Subdivision.proper_dual_of_subdivided_wall_charts

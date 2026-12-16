import WellNestedWordProblem.MalnormalSpecialQuotients.WallStabilizerQuasiconvexity
import WellNestedWordProblem.MalnormalSpecialQuotients.UniformJoinedHalfspaces
import WellNestedWordProblem.CubicalGeometry.CosetPeripheralGeometry

/-! Finite banks of local walls and of their matches supply a
proper cocompact principal dual. The transverse edges are read
on the actual splitting tree. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open SimpleGraph WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.Walls.CubicalCenter
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Transverse WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G T V : Type} [GroupLaw G] [MulAction G V] {ev : T → G} {X : SimpleGraph V}
variable {W U : V → Type} (F : WallMatches X W)
variable (A : WallSideCharts (P:=U) F) (D : GroupWallCharts (G:=G) F A)
variable (moves : ∀ (g : G) {x y : V},X.Adj x y → X.Adj (g • x) (g • y))

theorem one_edge_list_covers_darts (e : X.Dart) (one : ∀ x y,X.Adj x y → Cross G e.fst e.snd x y) :
    ∀ d : X.Dart,∃ a∈[e,e.symm],∃ g : G,d=translateTreeDart moves g a := by
  intro d
  rcases one d.fst d.snd d.adj with ⟨g,h|h⟩
  · exact ⟨e,by simp,g,Dart.ext _ _ (Prod.ext h.1.symm h.2.symm)⟩
  · exact ⟨e.symm,by simp,g,Dart.ext _ _ (Prod.ext h.2.symm h.1.symm)⟩

theorem one_edge_transporters_nonempty (e : X.Dart) (one : ∀ x y,X.Adj x y → Cross G e.fst e.snd x y) :
    ∀ d : X.Dart,(edgeTransporters moves e d).Nonempty := by
  intro d
  rcases one d.fst d.snd d.adj with ⟨g,h|h⟩
  · exact ⟨g,Sym2.eq_iff.mpr (.inl h)⟩
  · exact ⟨g,Sym2.eq_iff.mpr (.inr h)⟩

set_option maxHeartbeats 1400000 in
include moves in
theorem proper_dual_of_joined_quasiconvex_wall_stabilizers
    (tree : X.IsTree) (safe : WithoutInversions G X) (base : Σ v,U v)
    (m : Marking ev) (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
    (treeMoves : ∀ g v,(D.chart g).treeMap v=g • v)
    (e : X.Dart) (one : ∀ x y,X.Adj x y → Cross G e.fst e.snd x y)
    (Q : ℕ) (edgeQC : SetConvex (wordDistance m) (edgeGroup G e.fst e.snd : Set G) Q)
    (almost : ∀ g∉edgeGroup G e.fst e.snd,
      Finite (edgeGroup G e.fst e.snd ⊓ (edgeGroup G e.fst e.snd).map (MulAut.conj g).toMonoidHom : Subgroup G))
    (finiteGerms : letI := assembledWallGermAction F A D
      HasOrbitBank (⊤ : Subgroup G) (Set.univ : Set (Σ v,W v)))
    (finiteMatches : letI := assembledMatchAction F A D
      HasOrbitBank (⊤ : Subgroup G) (Set.univ : Set (MatchingGerms F)))
    (localQC : letI := assembledWallGermAction F A D
      ∀ x : Σ v,W v,∃ R,SetConvex (wordDistance m) (MulAction.stabilizer G x : Set G) R)
    (inhabited : ∀ v,Nonempty (U v))
    (isometric : ∀ (g : G) u v,X.dist (g • u) (g • v)=X.dist u v)
    (types : ∀ (g : G) v,¬X.Adj v (g • v))
    (localFinite : ∀ v (x y : U v),{w : W v | A.sign v w x≠A.sign v w y}.Finite)
    (proper : ∀ (x : Σ v,U v) r,
      {g : G | ∃ fixed : (D.chart g).treeMap x.1=x.1,
        {w : W x.1 | A.sign x.1 w x.2≠A.sign x.1 w (fixed ▸ (D.chart g).siteMap x.1 x.2)}.ncard≤r}.Finite) :
    ∃ s : List (Set G),∃ _ : Discrete s,
      Nonempty (LocalFamily s) ∧ (∀ c : Finset (Orientation s),Good c → Finite (stabilizer c)) ∧
        (∀ d : X.Dart,transverseTrace (fun g : G=>g • base.1) d∈orbits s) := by
  classical
  let _ := assembledWallGermAction F A D
  let _ := assembledWallAction F A D
  let _ := assembledSiteAction F A D
  let _ := treeDartAction (G:=G) moves
  let _ := joinedTreeWallAction moves F A D
  have germs := finiteGerms
  obtain ⟨I,fin,r,view⟩ := germs
  let _ : Finite I := fin
  let _ : Fintype I := Fintype.ofFinite I
  let label (x : Σ v,W v) := F.globalWall x.1 x.2
  let reps := (Finset.univ : Finset I).toList.map (label ∘ r)
  have cover (w : GlobalWall F) :
      ∃ u∈reps,∃ g : G,w=globalWallChartMap F A (D.chart g) u := by
    obtain ⟨x,rfl⟩ := Quotient.exists_rep w
    have belongs : x∈orbitBank (⊤ : Subgroup G) r := view.symm ▸ Set.mem_univ x
    obtain ⟨i,g,rfl⟩ := belongs
    exact ⟨label (r i),List.mem_map.mpr ⟨i,by simp,rfl⟩,g.val,rfl⟩
  have edgeHit := one_edge_transporters_nonempty moves e one
  have joinedQC (u : GlobalWall F ⊕ X.Dart) :
      ∃ R,SetConvex (wordDistance m) (MulAction.stabilizer G u : Set G) R := by
    cases u with
    | inl w =>
      have eq : MulAction.stabilizer G (Sum.inl (β:=X.Dart) w)=MulAction.stabilizer G w := by
        ext h
        exact Sum.inl_injective.eq_iff
      rw [eq]
      exact wall_stabilizer_quasiconvex_of_local_stabilizers F A D moves m tree safe C hyp treeMoves e edgeHit
        Q edgeQC almost finiteGerms finiteMatches w (fun x _=>localQC x)
    | inr d =>
      have actual : MulAction.stabilizer G (Sum.inr (α:=GlobalWall F) d)=edgeGroup G d.fst d.snd := by
        ext h
        change Sum.inr (α:=GlobalWall F) (translateTreeDart moves h d)=Sum.inr d ↔ _
        rw [Sum.inr_injective.eq_iff]
        exact ⟨fun eq=>⟨congrArg (fun e : X.Dart=>e.fst) eq,congrArg (fun e : X.Dart=>e.snd) eq⟩,
          fun ⟨l,r⟩=>Dart.ext _ _ (Prod.ext l r)⟩
      rw [actual]
      obtain ⟨g,h|h⟩ := one d.fst d.snd d.adj
      · have eq : edgeGroup G d.fst d.snd=(edgeGroup G e.fst e.snd).map (MulAut.conj g).toMonoidHom := by
          rw [←h.1,←h.2,edge_group_translate]
        rw [eq]
        exact WellNestedWordProblem.CubicalGeometry.Depth.conjugate_convex m C hyp _ g edgeQC
      · have eq : edgeGroup G d.fst d.snd=(edgeGroup G e.fst e.snd).map (MulAut.conj g).toMonoidHom := by
          rw [←h.2,←h.1,edge_group_translate,show edgeGroup G e.snd e.fst=edgeGroup G e.fst e.snd from inf_comm ..]
        rw [eq]
        exact WellNestedWordProblem.CubicalGeometry.Depth.conjugate_convex m C hyp _ g edgeQC
  let s := reps.map (Sum.inl (β:=X.Dart)) ++ [e,e.symm].map (Sum.inr (α:=GlobalWall F))
  obtain ⟨R,convex⟩ := all_seed_sides_quasiconvex_of_wall_stabilizers m (joinedTreeWallSide F A tree) base
    (joined_tree_walls_equivariant moves F A D tree treeMoves) s C hyp (fun u _=>joinedQC u)
    (joined_tree_wall_separators_finite F A tree localFinite)
  exact proper_joined_tree_wall_seeds moves F A D tree base reps cover [e,e.symm] (one_edge_list_covers_darts moves e one)
    treeMoves inhabited isometric types localFinite proper m C R hyp convex

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.proper_dual_of_joined_quasiconvex_wall_stabilizers

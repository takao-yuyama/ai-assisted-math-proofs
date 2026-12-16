import WellNestedWordProblem.MalnormalSpecialQuotients.EquivariantTreeWalls
import WellNestedWordProblem.MalnormalSpecialQuotients.TransverseWallTrace
import WellNestedWordProblem.MalnormalSpecialQuotients.TransverseTreeReading
import WellNestedWordProblem.CubicalGeometry.WallTreePrincipalProperness

/-! Adjoin all transverse tree walls to the walls assembled
from vertex charts. Only finitely many separating darts can
lie between two sites, even at a vertex of infinite valence. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open SimpleGraph WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.Walls.CubicalCenter
open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.Geometry.Quasiconvex
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G V : Type} [GroupLaw G] [MulAction G V] {X : SimpleGraph V}

omit [GroupLaw G] [MulAction G V] in
theorem finite_separating_tree_darts (tree : X.IsTree) (x y : V) :
    {d : X.Dart | transverseSign d x≠transverseSign d y}.Finite := by
  classical
  obtain ⟨p,_,_⟩ := tree.connected.exists_path_of_dist x y
  apply ((p.darts.toFinset.finite_toSet).union ((p.darts.toFinset.finite_toSet).image Dart.symm)).subset
  intro d separates
  have crosses : d.edge∈p.edges := by
    by_contra misses
    exact separates (transverse_sign_reachable d ⟨p.toDeleteEdge _ misses⟩)
  rw [p.edges_eq_map_darts] at crosses
  obtain ⟨e,he,eq⟩ := List.mem_map.mp crosses
  rcases Sym2.eq_iff.mp eq with ⟨l,r⟩|⟨l,r⟩
  · have same : e=d := Dart.ext _ _ (Prod.ext l r)
    exact .inl (List.mem_toFinset.mpr (same ▸ he))
  · have same : e.symm=d := Dart.ext _ _ (Prod.ext r l)
    exact .inr ⟨e,List.mem_toFinset.mpr he,same⟩

variable (moves : ∀ (g : G) {x y : V}, X.Adj x y → X.Adj (g • x) (g • y))

@[instance_reducible] def treeDartAction : MulAction G X.Dart where
  smul g d := translateTreeDart moves g d
  one_smul d := Dart.ext _ _ (Prod.ext (one_smul G d.fst) (one_smul G d.snd))
  mul_smul g h d := Dart.ext _ _ (Prod.ext (mul_smul g h d.fst) (mul_smul g h d.snd))

variable {W P : V → Type}
variable (F : WallMatches X W) (B : WallSideCharts (P:=P) F)
variable (C : GroupWallCharts (G:=G) F B)
variable (tree : X.IsTree)

def joinedTreeWallSide (w : GlobalWall F ⊕ X.Dart) (x : Σ v, P v) : Bool :=
  w.elim (fun c => gluedSide F B tree c x) (fun d => transverseSign d x.1)

@[instance_reducible] def joinedTreeWallAction : MulAction G (GlobalWall F ⊕ X.Dart) := by
  let _ := assembledWallAction F B C
  let _ := treeDartAction (G:=G) moves
  exact {
    smul g := Sum.map (g • ·) (g • ·)
    one_smul := fun w=>by cases w with
      | inl z=>exact congrArg Sum.inl (one_smul G z)
      | inr z=>exact congrArg Sum.inr (one_smul G z)
    mul_smul := fun g h w=>by cases w with
      | inl z=>exact congrArg Sum.inl (mul_smul g h z)
      | inr z=>exact congrArg Sum.inr (mul_smul g h z) }

theorem joined_tree_wall_separators_finite
    (localFinite : ∀ v (x y : P v), {w : W v | B.sign v w x≠B.sign v w y}.Finite)
    (x y : Σ v, P v) : (physicalSeparators (joinedTreeWallSide F B tree) x y).Finite := by
  apply (((separating_glued_walls_finite F B tree localFinite x y).image Sum.inl).union
    ((finite_separating_tree_darts tree x.1 y.1).image Sum.inr)).subset
  rintro (w|d) diff
  · exact .inl ⟨w,diff,rfl⟩
  · exact .inr ⟨d,diff,rfl⟩

theorem joined_tree_walls_equivariant
    (treeMoves : ∀ g v,(C.chart g).treeMap v=g • v) :
    letI := assembledSiteAction F B C
    letI := joinedTreeWallAction moves F B C
    ∀ (g : G) (w : GlobalWall F ⊕ X.Dart) (x : Σ v, P v),
      joinedTreeWallSide F B tree (g • w) (g • x)=joinedTreeWallSide F B tree w x := by
  let _ := assembledSiteAction F B C
  let _ := joinedTreeWallAction moves F B C
  intro g w x
  cases w with
  | inl w => exact assembled_walls_are_equivariant F B C tree g w x
  | inr d =>
    change transverseSign (translateTreeDart moves g d) ((C.chart g).treeMap x.1)=transverseSign d x.1
    rw [treeMoves]
    exact transverse_sign_moves moves g d x.1

theorem proper_joined_tree_wall_seeds
    (base : Σ v, P v) (wallReps : List (GlobalWall F))
    (wallCover : ∀ w : GlobalWall F, ∃ u∈wallReps, ∃ g : G,w=globalWallChartMap F B (C.chart g) u)
    (dartReps : List X.Dart)
    (dartCover : ∀ d : X.Dart, ∃ e∈dartReps, ∃ g : G,d=translateTreeDart moves g e)
    (treeMoves : ∀ g v,(C.chart g).treeMap v=g • v)
    (inhabited : ∀ v,Nonempty (P v))
    (isometric : ∀ (g : G) u v, X.dist (g • u) (g • v)=X.dist u v)
    (types : ∀ (g : G) v, ¬ X.Adj v (g • v))
    (localFinite : ∀ v (x y : P v), {w : W v | B.sign v w x≠B.sign v w y}.Finite)
    (proper : ∀ (x : Σ v,P v) r,
      {g : G | ∃ fixed : (C.chart g).treeMap x.1=x.1,
        {w : W x.1 | B.sign x.1 w x.2≠B.sign x.1 w (fixed ▸ (C.chart g).siteMap x.1 x.2)}.ncard≤r}.Finite)
    {L : Type} {eval : L → G} (m : Marking eval) (δ Q : ℕ) (hyper : Rips.FourPoint (wordDistance m) δ)
    (convex : letI := assembledSiteAction F B C
      letI := joinedTreeWallAction moves F B C
      let reps : List (GlobalWall F ⊕ X.Dart) := wallReps.map Sum.inl ++ dartReps.map Sum.inr
      ∀ U∈orbits (reps.map (pulledSide (G:=G) (joinedTreeWallSide F B tree) base)),
        SetConvex (wordDistance m) U Q) :
    ∃ s : List (Set G), ∃ _ : Discrete s,
      Nonempty (LocalFamily s) ∧ (∀ c : Finset (Orientation s), Good c → Finite (stabilizer c)) ∧
        (∀ d : X.Dart, transverseTrace (fun g : G=>g • base.1) d∈orbits s) := by
  let _ := assembledSiteAction F B C
  let _ := joinedTreeWallAction moves F B C
  let side := joinedTreeWallSide F B tree
  let reps : List (GlobalWall F ⊕ X.Dart) := wallReps.map Sum.inl ++ dartReps.map Sum.inr
  let s := reps.map (pulledSide (G:=G) side base)
  have cover (w : GlobalWall F ⊕ X.Dart) : ∃ w₀∈reps,∃ g : G,w=g • w₀ := by
    cases w with
    | inl w =>
      obtain ⟨u,mem,g,read⟩ := wallCover w
      exact ⟨.inl u,List.mem_append_left _ (List.mem_map.mpr ⟨u,mem,rfl⟩),g,congrArg Sum.inl read⟩
    | inr d =>
      obtain ⟨u,mem,g,read⟩ := dartCover d
      exact ⟨.inr u,List.mem_append_right _ (List.mem_map.mpr ⟨u,mem,rfl⟩),g,congrArg Sum.inr read⟩
  have equiv := joined_tree_walls_equivariant moves F B C tree treeMoves
  have finite := joined_tree_wall_separators_finite F B tree localFinite
  have onto : Function.Surjective (Sigma.fst : (Σ v,P v) → V) := fun v=>⟨⟨v,(inhabited v).some⟩,rfl⟩
  have proper' (x : Σ v,P v) (r : ℕ) :
      {g : G | g • x.1=x.1 ∧ (physicalSeparators side x (g • x)).ncard≤r}.Finite := by
    apply (proper x r).subset
    rintro g ⟨fix,bound⟩
    have same : (C.chart g).treeMap x.1=x.1 := (treeMoves g x.1).trans fix
    let moved : P x.1 := same ▸ (C.chart g).siteMap x.1 x.2
    have chart : (⟨x.1,moved⟩ : Σ v,P v)=g • x := by
      apply Sigma.ext same.symm
      exact (heq_of_eq (rfl : moved=moved)).trans (eqRec_heq same _)
    have injective : Function.Injective (fun w : W x.1 => Sum.inl (α:=GlobalWall F) (β:=X.Dart) (F.globalWall x.1 w)) :=
      Sum.inl_injective.comp (global_wall_injective_at_vertex F tree x.1)
    let localCuts : Set (W x.1) := {w | B.sign x.1 w x.2≠B.sign x.1 w moved}
    have into : (fun w : W x.1=>Sum.inl (F.globalWall x.1 w)) '' localCuts⊆physicalSeparators side x (g • x) := by
      rintro _ ⟨w,sep,rfl⟩
      rw [←chart]
      change gluedSide F B tree (F.globalWall x.1 w) x≠gluedSide F B tree (F.globalWall x.1 w) ⟨x.1,moved⟩
      obtain ⟨t,u⟩ := x
      rw [glued_side_of_local_wall F B tree,glued_side_of_local_wall F B tree]
      exact sep
    have count := Set.ncard_le_ncard into (finite x (g • x))
    rw [Set.ncard_image_of_injective _ injective] at count
    exact ⟨same,count.trans bound⟩
  have action_projection (g : G) (v : Σ t,P t) : (g • v).1=g • v.1 := treeMoves g v.1
  obtain ⟨bank,stabs⟩ := proper_cocompact_wall_family_of_tree_wallspaces tree side base reps cover equiv finite
    Sigma.fst onto action_projection isometric types ⟨Sum.inr,Sum.inr_injective⟩ (fun _ _=>rfl) proper' m δ Q hyper convex
  refine ⟨s,equivariant_wall_orbits_yield_discrete_seeds side base reps equiv finite,bank,stabs,?_⟩
  intro d
  have read := pulled_side_occurs_in_seed_orbits side base reps cover equiv (Sum.inr d)
  convert read using 1
  ext g
  change transverseSign d (g • base.1)=true ↔ transverseSign d (g • base).1=true
  rw [action_projection]

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.proper_joined_tree_wall_seeds

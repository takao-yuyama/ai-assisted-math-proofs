import WellNestedWordProblem.FiniteCyclicHierarchy.ResolutionChildAction
import WellNestedWordProblem.FiniteCyclicHierarchy.ResolutionTreeProof

/-! Stabilizers under the resolution map. The pieces selected over
ordinary target vertices have free edge action. -/

namespace WellNestedWordProblem.FiniteCyclicHierarchy.Placement

open SimpleGraph WellNestedWordProblem.Classification MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision
open WellNestedWordProblem.FiniteCyclicHierarchy.Complex.LocalResolution (tag vertexTag port vertexTag_port)
variable {G : Type} [Group G] {P : ActionComplex G} {S : ResolutionTree G} (L : Placement P S)
variable (faces : Nonempty P.Face)

local instance instMulActionV_wNCyclicHierarchyResolutionChildStabilizers : MulAction G P.V := P.action
local instance instMulActionV_wNCyclicHierarchyResolutionChildStabilizers_1 : MulAction G S.V := S.vertexAction

theorem node_fixed_projection {u : L.Node} {g : G} (fixes : L.moveNode g u = u) :
    g • u.fst = u.fst := congrArg Sigma.fst fixes

private theorem stab_special (u : L.Node) (special : S.special u.fst) :
    IsCyclic (L.ChildStab faces u) := by
  let _ := S.special_cyclic u.fst special
  let hom : L.ChildStab faces u →* WNPlane.FreeFactors.Fix S.action u.fst :=
    { toFun := fun g => ⟨g.val, L.node_fixed_projection g.property⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  exact isCyclic_of_injective hom (fun _ _ eq => Subtype.ext (congrArg (fun g : WNPlane.FreeFactors.Fix S.action u.fst => g.val) eq))

theorem resolved_bad_stabilizer [Group.FG G] (tf : ∀ g : G, IsOfFinOrder g → g = 1)
    (single : ∀ a b : P.complex.graph.Dart, P.complex.block a = P.complex.block b)
    (bad : ¬ ∃ h, FiniteCyclicHierarchy G h) :
    ∃ u : L.Node, ¬ S.special u.fst ∧ Group.FG (L.ChildStab faces u) ∧
      ¬ ∃ h, FiniteCyclicHierarchy (L.ChildStab faces u) h := by
  let _ := L.nodeAction faces
  have no (g : G) (u v : L.Node) (adj : L.resolvedGraph.Adj u v)
      (front : g • u = v) (back : g • v = u) : False :=
    S.noInversion g u.fst v.fst (L.resolved_adj_projects adj) (congrArg Sigma.fst front) (congrArg Sigma.fst back)
  have cyclic (u v : L.Node) (adj : L.resolvedGraph.Adj u v) :
      IsCyclic (MulAction.stabilizer G u ⊓ MulAction.stabilizer G v : Subgroup G) := by
    let _ := S.edge_cyclic u.fst v.fst (L.resolved_adj_projects adj)
    let hom : (MulAction.stabilizer G u ⊓ MulAction.stabilizer G v : Subgroup G) →*
        (WNPlane.FreeFactors.Fix S.action u.fst ⊓ WNPlane.FreeFactors.Fix S.action v.fst : Subgroup G) :=
      { toFun := fun g => ⟨g.val, L.node_fixed_projection g.property.1, L.node_fixed_projection g.property.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    exact isCyclic_of_injective hom (fun _ _ eq => Subtype.ext (congrArg (fun g : (WNPlane.FreeFactors.Fix S.action u.fst ⊓ WNPlane.FreeFactors.Fix S.action v.fst : Subgroup G) => g.val) eq))
  obtain ⟨u, fg, uBad⟩ := bad_stabilizer_of_tree (L.resolvedGraph_isTree faces single)
    (L.resolved_preserves faces) no cyclic bad
  have ordinary : ¬ S.special u.fst := by
    intro special
    let H := L.ChildStab faces u
    exact uBad ⟨0, hierarchy_of_cyclic
      (torsionfree_preimage tf H.subtype H.subtype_injective) (L.stab_special faces u special)⟩
  exact ⟨u, ordinary, fg, uBad⟩

private def readAnchor (s : L.Site) : Option P.V :=
  match s.snd with
  | .inl u => some u.val
  | .inr _ => none

private def readNeighbor (s : L.Site) : Option S.V :=
  match s.snd with
  | .inl _ => none
  | .inr a => some a.1.val

private theorem anchor_fixed {m : S.V} (g : G) (x : {x : P.V // L.branch m x = none})
    (fixed : L.moveSite g ⟨m, .inl x⟩ = ⟨m, .inl x⟩) : g • x.val = x.val :=
  Option.some.inj (congrArg L.readAnchor fixed)

private theorem neighbor_fixed {m : S.V} (g : G)
    (d : (d : L.Direction m) × P.complex.Track (Complex.LocalResolution.color (L.branch m) d))
    (fixed : L.moveSite g ⟨m, .inr d⟩ = ⟨m, .inr d⟩) : g • d.1.val = d.1.val :=
  Option.some.inj (congrArg L.readNeighbor fixed)

private theorem anchor_turn_free {m n : S.V} {x : P.V} (anchor : L.branch m x = none)
    (ordinary : ¬ S.special m) (adj : S.graph.Adj m n) (g : G)
    (atX : g • x = x) (atN : g • n = n) : g = 1 :=
  (L.safe x m (L.branch_eq_none.mp anchor)).2 ordinary n adj g atX atN

theorem child_cyclic_vertices (u : L.Node) :
    let _ := L.childAction faces u
    ∀ v : L.ChildVertex u, IsCyclic (MulAction.stabilizer (L.ChildStab faces u) v) := by
  dsimp only
  let _ := L.childAction faces u
  intro v
  let K := MulAction.stabilizer (L.ChildStab faces u) v
  have fixed (k : K) : L.moveSite k.val.val (L.pack u v) = L.pack u v :=
    (L.pack_smul faces u k.val v).symm.trans (congrArg (L.pack u) k.property)
  cases h : v.val with
  | inl x =>
    let _ := P.cyclicVertices x.val
    let hom : K →* MulAction.stabilizer G x.val :=
      { toFun := fun k => ⟨k.val.val, L.anchor_fixed k.val.val x
          (by simpa only [pack, h] using fixed k)⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    exact isCyclic_of_injective hom (fun _ _ eq => Subtype.ext (Subtype.ext (congrArg (fun h : MulAction.stabilizer G x.val => h.val) eq)))
  | inr d =>
    let _ := S.edge_cyclic u.fst d.1.val d.1.property
    let hom : K →* (WNPlane.FreeFactors.Fix S.action u.fst ⊓ WNPlane.FreeFactors.Fix S.action d.1.val : Subgroup G) :=
      { toFun := fun k => ⟨k.val.val, L.node_fixed_projection k.val.property,
          L.neighbor_fixed k.val.val d (by simpa only [pack, h] using fixed k)⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    exact isCyclic_of_injective hom (fun _ _ eq => Subtype.ext (Subtype.ext (congrArg (fun h : (WNPlane.FreeFactors.Fix S.action u.fst ⊓ WNPlane.FreeFactors.Fix S.action d.1.val : Subgroup G) => h.val) eq)))

private theorem fixed_local_edge {m : S.V} (ordinary : ¬ S.special m)
    {a b : L.LocalVertex m} (adj : (L.localComplex m).graph.Adj a b) (g : G)
    (atM : g • m = m)
    (atA : L.moveSite g ⟨m, a⟩ = ⟨m, a⟩) (atB : L.moveSite g ⟨m, b⟩ = ⟨m, b⟩) : g = 1 := by
  obtain ⟨x, y, edge, different, aEq, bEq⟩ := adj
  have tagA : vertexTag P.complex (L.branch m) a = tag (L.branch m) x :=
    (congrArg (vertexTag P.complex (L.branch m)) aEq).symm.trans (vertexTag_port _ _ _ _)
  have tagB : vertexTag P.complex (L.branch m) b = tag (L.branch m) y :=
    (congrArg (vertexTag P.complex (L.branch m)) bEq).symm.trans (vertexTag_port _ _ _ _)
  cases a with
  | inl u =>
    cases b with
    | inl v =>
      have sameX : L.branch m x = none → x = u.val := fun hx => Sum.inl.inj (by
        simpa only [hx, tag, Option.elim_none, vertexTag] using tagA.symm)
      have sameY : L.branch m y = none → y = v.val := fun hy => Sum.inl.inj (by
        simpa only [hy, tag, Option.elim_none, vertexTag] using tagB.symm)
      have hx : L.branch m x = none := by
        cases k : L.branch m x
        · rfl
        · simp [tag, k, vertexTag] at tagA
      have hy : L.branch m y = none := by
        cases k : L.branch m y
        · rfl
        · simp [tag, k, vertexTag] at tagB
      apply P.freeEdges g edge
      · rw [sameX hx]
        exact L.anchor_fixed g u atA
      · rw [sameY hy]
        exact L.anchor_fixed g v atB
    | inr d =>
      exact L.anchor_turn_free u.property ordinary d.1.property g
        (L.anchor_fixed g u atA) (L.neighbor_fixed g d atB)
  | inr d =>
    cases b with
    | inl v =>
      exact L.anchor_turn_free v.property ordinary d.1.property g
        (L.anchor_fixed g v atB) (L.neighbor_fixed g d atA)
    | inr e =>
      have ne : d.1.val ≠ e.1.val := fun eq => different
        (tagA.symm.trans ((congrArg Sum.inr (Subtype.ext eq)).trans tagB))
      exact S.ordinary_turn_free m d.1.val e.1.val d.1.property e.1.property ordinary ne g atM
        (L.neighbor_fixed g d atA) (L.neighbor_fixed g e atB)

theorem child_free_edges (u : L.Node) (ordinary : ¬ S.special u.fst) :
    let _ := L.childAction faces u
    (L.childComplex u).FreeEdges (G := L.ChildStab faces u) := by
  dsimp only
  let _ := L.childAction faces u
  intro g x y adj atX atY
  refine Subtype.ext (L.fixed_local_edge ordinary adj g.val (L.node_fixed_projection g.property) ?_ ?_)
  · exact (L.pack_smul faces u g x).symm.trans (congrArg (L.pack u) atX)
  · exact (L.pack_smul faces u g y).symm.trans (congrArg (L.pack u) atY)

end WellNestedWordProblem.FiniteCyclicHierarchy.Placement

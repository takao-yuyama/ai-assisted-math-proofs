import WellNestedWordProblem.FiniteCyclicHierarchy.ResolutionGraph

/-! Equivariance of the local resolution under the action on the source
complex and the target tree. -/

namespace WellNestedWordProblem.FiniteCyclicHierarchy.Placement

open SimpleGraph
open WellNestedWordProblem.FiniteCyclicHierarchy.Complex.LocalResolution (tag color port portCrossing port_of_none port_of_some)
variable {G : Type} [Group G] {P : ActionComplex G} {S : ResolutionTree G} (L : Placement P S)

local instance instMulActionV_wNCyclicHierarchyResolutionMoves : MulAction G P.V := P.action
local instance instMulActionV_wNCyclicHierarchyResolutionMoves_1 : MulAction G S.V := S.vertexAction
local instance instMulActionOrientation_wNCyclicHierarchyResolutionMoves : MulAction G S.Orientation := S.orientationAction

theorem forward_translate (g : G) (x : P.V) (m n : S.V) :
    (L.route (g • x)).forward (g • m) (g • n) ↔ (L.route x).forward m n := by
  rw [L.equivariant]
  exact TreeOrientation.smul_forward_iff S.preserves g (L.route x) m n

def moveDirection (g : G) {m : S.V} (d : L.Direction m) : L.Direction (g • m) :=
  ⟨g • d.val, S.preserves g d.property⟩

theorem branch_move_none (g : G) {m : S.V} {x : P.V} (h : L.branch m x = none) :
    L.branch (g • m) (g • x) = none := by
  apply L.branch_eq_none.mpr
  intro y arrow
  have read := (L.forward_translate g x m (g⁻¹ • y)).mp
    (by simpa only [smul_inv_smul] using arrow)
  exact (L.branch_eq_none.mp h) _ read

theorem branch_move_some (g : G) {m : S.V} {x : P.V} {d : L.Direction m}
    (h : L.branch m x = some d) : L.branch (g • m) (g • x) = some (L.moveDirection g d) :=
  L.branch_eq_some.mpr ((L.forward_translate g x m d.val).mpr (L.branch_eq_some.mp h))

theorem tag_move (g : G) (m : S.V) (x : P.V) :
    tag (L.branch (g • m)) (g • x) = Sum.map (g • ·) (L.moveDirection g) (tag (L.branch m) x) := by
  cases hb : L.branch m x
  · simp only [tag, hb, L.branch_move_none g hb, Option.elim_none, Sum.map_inl]
  · simp only [tag, hb, L.branch_move_some g hb, Option.elim_some, Sum.map_inr]

theorem tag_move_different (g : G) {m : S.V} {x y : P.V}
    (ne : tag (L.branch m) x ≠ tag (L.branch m) y) :
    tag (L.branch (g • m)) (g • x) ≠ tag (L.branch (g • m)) (g • y) := by
  rw [L.tag_move, L.tag_move]
  apply Function.Injective.ne _ ne
  rintro (x|d) (y|e) same
  · have eq := congrArg (g⁻¹ • ·) (Sum.inl.inj same : g • x = g • y)
    exact congrArg Sum.inl (by simpa only [inv_smul_smul] using eq)
  · cases same
  · cases same
  · have eq := congrArg (g⁻¹ • ·)
      (congrArg Subtype.val (Sum.inr.inj same : L.moveDirection g d = L.moveDirection g e))
    exact congrArg Sum.inr (Subtype.ext (by simpa only [moveDirection, inv_smul_smul] using eq))

theorem direction_color_move (g : G) {m : S.V} (d : L.Direction m) (x : P.V) :
    color (L.branch (g • m)) (L.moveDirection g d) (g • x) = color (L.branch m) d x := by
  classical
  have first : color (L.branch (g • m)) (L.moveDirection g d) (g • x) = true ↔
      (L.route (g • x)).forward (g • m) (g • d.val) :=
    L.edgeColor_def ⟨(g • m, g • d.val), S.preserves g d.property⟩ (g • x)
  have second : color (L.branch m) d x = true ↔ (L.route x).forward m d.val :=
    L.edgeColor_def ⟨(m, d.val), d.property⟩ x
  have eq := first.trans ((L.forward_translate g x m d.val).trans second.symm)
  cases h : color (L.branch m) d x <;>
    cases h' : color (L.branch (g • m)) (L.moveDirection g d) (g • x) <;> simp_all

noncomputable def moveLocal (g : G) {m : S.V} : L.LocalVertex m → L.LocalVertex (g • m)
  | .inl x => .inl ⟨g • x.val, L.branch_move_none g x.property⟩
  | .inr ⟨d, track⟩ => .inr ⟨L.moveDirection g d, Complex.mapTrack (X := P.complex) (g • ·) (fun {_ _} h => P.preserves.edge g h)
      (fun {_ _ _} h => P.preserves.face g h) (L.direction_color_move g d) track⟩

theorem moveLocal_port (g : G) {m : S.V} {x y : P.V} (edge : P.complex.graph.Adj x y)
    (diff : tag (L.branch m) x ≠ tag (L.branch m) y) :
    L.moveLocal g (port P.complex (L.branch m) edge diff) =
      port P.complex (L.branch (g • m)) (P.preserves.edge g edge) (L.tag_move_different g diff) := by
  cases hx : L.branch m x with
  | none =>
    rw [port_of_none P.complex _ edge diff hx, port_of_none P.complex _ _ _ (L.branch_move_none g hx)]
    rfl
  | some d =>
    rw [port_of_some P.complex _ edge diff hx, port_of_some P.complex _ _ _ (L.branch_move_some g hx)]
    change (Sum.inr ⟨L.moveDirection g d, Complex.mapTrack (X := P.complex) (g • ·) (fun {_ _} h => P.preserves.edge g h)
      (fun {_ _ _} h => P.preserves.face g h) (L.direction_color_move g d)
        (P.complex.track _ (portCrossing P.complex _ edge diff hx))⟩ : L.LocalVertex (g • m)) = _
    rw [Complex.mapTrack_mk]
    apply congrArg (fun q => (Sum.inr ⟨L.moveDirection g d, q⟩ : L.LocalVertex (g • m)))
    apply congrArg (P.complex.track _)
    exact Complex.Crossing.ext rfl rfl

theorem moveLocal_adj (g : G) {m : S.V} {u v : L.LocalVertex m}
    (h : (L.localComplex m).graph.Adj u v) :
    (L.localComplex (g • m)).graph.Adj (L.moveLocal g u) (L.moveLocal g v) := by
  obtain ⟨x, y, edge, diff, rfl, rfl⟩ := h
  rw [L.moveLocal_port, L.moveLocal_port]
  exact ⟨g • x, g • y, P.preserves.edge g edge, L.tag_move_different g diff, rfl, rfl⟩

theorem moveLocal_face (g : G) {m : S.V} {u v w : L.LocalVertex m}
    (h : (L.localComplex m).face u v w) :
    (L.localComplex (g • m)).face (L.moveLocal g u) (L.moveLocal g v) (L.moveLocal g w) := by
  obtain ⟨x, y, z, tri, xy, yz, zx, rfl, rfl, rfl⟩ := h
  rw [L.moveLocal_port, L.moveLocal_port, L.moveLocal_port]
  exact ⟨g • x, g • y, g • z, P.preserves.face g tri,
    L.tag_move_different g xy, L.tag_move_different g yz, L.tag_move_different g zx, rfl, rfl, rfl⟩

noncomputable def moveNode (g : G) (u : L.Node) : L.Node :=
  ⟨g • u.fst, u.snd.lift (fun v => (L.localComplex (g • u.fst)).graph.connectedComponentMk (L.moveLocal g v))
    (fun _ _ path _ => SimpleGraph.ConnectedComponent.sound
      (path.reachable.map ⟨L.moveLocal g, L.moveLocal_adj g⟩))⟩

theorem moveNode_nodeAt (g : G) (m : S.V) (v : L.LocalVertex m) :
    L.moveNode g (L.nodeAt m v) = L.nodeAt (g • m) (L.moveLocal g v) := rfl

theorem between_move (g : G) {m : S.V} {x y : P.V}
    (b : (L.route x).Between (L.route y) m) : (L.route (g • x)).Between (L.route (g • y)) (g • m) := by
  intro w first second
  have hx : (L.route x).forward m (g⁻¹ • w) := (L.forward_translate g x m (g⁻¹ • w)).mp
    (by simpa only [smul_inv_smul] using first)
  have hy : (L.route y).forward m (g⁻¹ • w) := (L.forward_translate g y m (g⁻¹ • w)).mp
    (by simpa only [smul_inv_smul] using second)
  exact b _ hx hy

abbrev moveSourceEdge (_ : Placement P S) (g : G) (e : P.complex.graph.Dart) : P.complex.graph.Dart :=
  P.complex.dart (P.preserves.edge g e.adj)

theorem moveNode_alongNode (g : G) (e : P.complex.graph.Dart) {m : S.V}
    (here : (L.route e.fst).Between (L.route e.snd) m) :
    L.moveNode g (L.alongNode e here) =
      L.alongNode (L.moveSourceEdge g e) (L.between_move g here) := by
  unfold alongNode
  rw [L.moveNode_nodeAt, L.moveLocal_port]
  rfl

abbrev Site := (m : S.V) × L.LocalVertex m

noncomputable def moveSite (g : G) (s : L.Site) : L.Site :=
  ⟨g • s.fst, L.moveLocal g s.snd⟩

noncomputable def siteOfEdge (e : P.complex.graph.Dart) (m : S.V)
    (between : (L.route e.fst).Between (L.route e.snd) m) : L.Site :=
  ⟨m, port P.complex (L.branch m) e.adj (L.distinct_tags_of_between e.adj.ne between)⟩

private theorem siteOfEdge_congr {e e' : P.complex.graph.Dart} {m m' : S.V}
    (eqEdge : e = e') (eqTree : m = m')
    (between : (L.route e.fst).Between (L.route e.snd) m)
    (between' : (L.route e'.fst).Between (L.route e'.snd) m') :
    L.siteOfEdge e m between = L.siteOfEdge e' m' between' := by
  subst e'
  subst m'
  rfl

theorem moveSite_siteOfEdge (g : G) (e : P.complex.graph.Dart) (m : S.V)
    (between : (L.route e.fst).Between (L.route e.snd) m) :
    L.moveSite g (L.siteOfEdge e m between) =
      L.siteOfEdge (L.moveSourceEdge g e) (g • m) (L.between_move g between) := by
  exact congrArg (Sigma.mk (g • m)) (L.moveLocal_port g e.adj _)

theorem exists_siteOfEdge (face : Nonempty P.Face) (s : L.Site) :
    ∃ (e : P.complex.graph.Dart) (between : (L.route e.fst).Between (L.route e.snd) s.fst),
      L.siteOfEdge e s.fst between = s := by
  obtain ⟨m, x⟩ := s
  obtain ⟨e, between, eq⟩ := L.localVertex_has_port (source_incident (P := P) face) m x
  exact ⟨e, between, congrArg (Sigma.mk m) eq⟩

@[instance_reducible] noncomputable def siteAction (face : Nonempty P.Face) : MulAction G L.Site where
  smul := L.moveSite
  one_smul s := by
    obtain ⟨e, between, eq⟩ := L.exists_siteOfEdge face s
    change L.moveSite 1 s = s
    rw [← eq, L.moveSite_siteOfEdge]
    have eqEdge : L.moveSourceEdge 1 e = e := by ext <;> exact one_smul G _
    exact L.siteOfEdge_congr eqEdge (one_smul G _) _ _
  mul_smul g h s := by
    obtain ⟨e, between, eq⟩ := L.exists_siteOfEdge face s
    change L.moveSite (g * h) s = L.moveSite g (L.moveSite h s)
    have mid : (L.route (L.moveSourceEdge h e).fst).Between
        (L.route (L.moveSourceEdge h e).snd) (h • s.fst) := L.between_move h between
    have eqEdge : L.moveSourceEdge (g * h) e = L.moveSourceEdge g (L.moveSourceEdge h e) := by
      ext <;> exact mul_smul g h _
    rw [← eq]
    exact (L.moveSite_siteOfEdge (g * h) e s.fst between).trans
      ((L.siteOfEdge_congr eqEdge (mul_smul g h _) _ _).trans
        ((L.moveSite_siteOfEdge g (L.moveSourceEdge h e) (h • s.fst) mid).symm.trans
          (congrArg (L.moveSite g) (L.moveSite_siteOfEdge h e s.fst between).symm)))

noncomputable def toNode (s : L.Site) : L.Node := L.nodeAt s.fst s.snd

theorem toNode_surjective : Function.Surjective L.toNode := by
  rintro ⟨m, c⟩
  obtain ⟨x, xEq⟩ := c.exists_rep
  exact ⟨⟨m, x⟩, congrArg (Sigma.mk m) xEq⟩

theorem toNode_move (g : G) (s : L.Site) : L.moveNode g (L.toNode s) = L.toNode (L.moveSite g s) :=
  L.moveNode_nodeAt g s.fst s.snd

@[instance_reducible] noncomputable def nodeAction (face : Nonempty P.Face) :
    MulAction G L.Node where
  smul := L.moveNode
  one_smul u := by
    let _ := L.siteAction face
    obtain ⟨s, rfl⟩ := L.toNode_surjective u
    change L.moveNode 1 (L.toNode s) = L.toNode s
    rw [L.toNode_move]
    exact congrArg L.toNode (one_smul G s)
  mul_smul g h u := by
    let _ := L.siteAction face
    obtain ⟨s, rfl⟩ := L.toNode_surjective u
    change L.moveNode (g * h) (L.toNode s) = L.moveNode g (L.moveNode h (L.toNode s))
    rw [L.toNode_move, L.toNode_move, L.toNode_move]
    exact congrArg L.toNode (mul_smul g h s)

abbrev moveTreeEdge (_ : Placement P S) (g : G) (e : S.graph.Dart) : S.graph.Dart :=
  ⟨(g • e.fst, g • e.snd), S.preserves g e.adj⟩

noncomputable def moveTrack (g : G) (e : S.graph.Dart) (p : L.Track e) :
    L.Track (L.moveTreeEdge g e) :=
  Complex.mapTrack (X := P.complex) (g • ·) (fun {_ _} h => P.preserves.edge g h) (fun {_ _ _} h => P.preserves.face g h)
    (L.direction_color_move g (m := e.fst) ⟨e.snd, e.adj⟩) p

theorem moveNode_sourceNode (g : G) (e : S.graph.Dart) (q : L.Track e) :
    L.moveNode g (L.sourceNode e q) = L.sourceNode (L.moveTreeEdge g e) (L.moveTrack g e q) := rfl

theorem moveNode_targetNode (g : G) (e : S.graph.Dart) (q : L.Track e) :
    L.moveNode g (L.targetNode e q) = L.targetNode (L.moveTreeEdge g e) (L.moveTrack g e q) := by
  induction q using Quotient.inductionOn with
  | _ crossing => rfl

theorem resolved_preserves (face : Nonempty P.Face) :
    let _ := L.nodeAction face
    WNPlane.TreeAction.Preserves G L.resolvedGraph := by
  dsimp only
  let _ := L.nodeAction face
  intro g u v adj
  change ∃ (d : S.graph.Dart) (t : L.Track d),
    (L.sourceNode d t = u ∧ L.targetNode d t = v) ∨
    (L.sourceNode d t = v ∧ L.targetNode d t = u) at adj
  obtain ⟨d, t, edge⟩ := adj
  rcases edge with via | via
  · refine ⟨L.moveTreeEdge g d, L.moveTrack g d t, Or.inl ?_⟩
    exact ⟨(L.moveNode_sourceNode g d t).symm.trans (congrArg (L.moveNode g) via.1),
      (L.moveNode_targetNode g d t).symm.trans (congrArg (L.moveNode g) via.2)⟩
  · refine ⟨L.moveTreeEdge g d, L.moveTrack g d t, Or.inr ?_⟩
    exact ⟨(L.moveNode_sourceNode g d t).symm.trans (congrArg (L.moveNode g) via.1),
      (L.moveNode_targetNode g d t).symm.trans (congrArg (L.moveNode g) via.2)⟩

end WellNestedWordProblem.FiniteCyclicHierarchy.Placement

import WellNestedWordProblem.RelativeSurfaceMaps.RetainedSubtree
import WellNestedWordProblem.RelativeSurfaceMaps.FreeGroupReduction
import WNGeometryTreeEndCut
import WNBassFreeVertexAction
import WNGrushkoOneEnded

namespace WellNestedWordProblem.Classification

open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WNPlane.FreeFactors
open WellNestedWordProblem.Geometry.TreeSplitting WellNestedWordProblem.Geometry.RayBoundary
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] WNPlane.projectInstance

variable {G V : Type} [Group G] {t : Rooted V}

private theorem edge_free_fixed_vertex {T : Type} {ev : T → G} (m : Marking ev)
    (one : OneEnded ev) (tf : ∀ g : G, IsOfFinOrder g → g = 1)
    (bad : ¬ ∃ H : Subgroup G, H.FiniteIndex ∧ IsFreeGroup H)
    {a : Action G V t} (no : NoInversion a) (free : WellNestedWordProblem.BassSerre.EdgeFree a) :
    ∃ v, ∀ g, a.act g v = v := by
  by_contra noFixed
  have moves (v : V) : ∃ g, a.act g v ≠ v := by
    by_contra! hold
    exact noFixed ⟨v, hold⟩
  have freeGroup := WellNestedWordProblem.BassSerre.free_of_trivial_vertex_stabilizers no free
    (fun g v h => WNPlane.TreeAction.one_ended_edge_free_vertex_free a m one tf free moves v g h)
  exact bad ⟨⊤, inferInstance, IsFreeGroup.ofMulEquiv Subgroup.topEquiv.symm⟩

open WellNestedWordProblem.RelativeSurfaceMaps.TreeContraction in
private theorem contraction_fibre_tree (contract : Set (Upper t)) (o : Vertex t contract) :
    ((graph t).induce {v | project t contract v = o}).IsTree := by
  let Y := {v | project t contract v = o}
  let X := contractedGraph t contract
  have projects {x y : V} (p : X.Walk x y) (hx : x ∈ Y) :
      ∀ v ∈ p.support, v ∈ Y := by
    induction p with
    | nil => simpa using hx
    | @cons x y z e p ih =>
      have same : project t contract x = project t contract y :=
        (project_eq_iff t contract).mpr (.rel _ _ e)
      intro v hv
      rcases List.mem_cons.mp hv with rfl | h
      · exact hx
      · exact ih (same.symm.trans hx) v h
  let _ : Nonempty Y := ⟨⟨o.val, project_retained t contract o⟩⟩
  refine ⟨⟨fun x y => ?_⟩, (is_tree t).isAcyclic.induce Y⟩
  obtain ⟨p⟩ := reachable_contract t contract (x.property.trans y.property.symm)
  exact (show ((X.induce Y).Reachable x y) from ⟨p.induce Y (projects p x.property)⟩).mono
    (fun _ _ e => contracted_subgraph t contract e)

open WellNestedWordProblem.RelativeSurfaceMaps.TreeContraction in
private theorem contract_nontrivial_edges (a : Action G V t) :
    Invariant t {e | Nontrivial (Fix a e.val ⊓ Fix a (t.parent e.val) : Subgroup G)} a := by
  intro g e live
  let _ : Nontrivial (Fix a e.val ⊓ Fix a (t.parent e.val) : Subgroup G) := live
  obtain ⟨z, hz⟩ := exists_ne (1 : (Fix a e.val ⊓ Fix a (t.parent e.val) : Subgroup G))
  have left := WellNestedWordProblem.BassSerre.Cylinders.conjugate_fixes (a := a) g z.property.1
  have right := WellNestedWordProblem.BassSerre.Cylinders.conjugate_fixes (a := a) g z.property.2
  have fixed : a.act (g * z.val * g⁻¹) (moveEdge a g e).val = (moveEdge a g e).val ∧
      a.act (g * z.val * g⁻¹) (t.parent (moveEdge a g e).val) = t.parent (moveEdge a g e).val := by
    rcases moveEdge_spec a g e with ⟨h, k⟩ | ⟨h, k⟩
    · rw [k, h]; exact ⟨left, right⟩
    · rw [k, h]; exact ⟨right, left⟩
  refine ⟨⟨⟨g * z.val * g⁻¹, fixed⟩, 1, fun eq => hz (Subtype.ext ?_)⟩⟩
  have val : g * z.val * g⁻¹ = (1 : G) := congrArg Subtype.val eq
  have step := congrArg (fun x : G => g⁻¹ * x * g) val
  simpa [mul_assoc] using step

theorem fg_subtree_action [Group.FG G] {X : SimpleGraph V} [MulAction G V]
    (tree : X.IsTree) (pres : WNPlane.TreeAction.Preserves G X) :
    ∃ (Y : SubMulAction G V) (D : Rooted Y),
      ∃ A : Action G Y D, (∀ g v, (A.act g v).val = g • v.val) ∧
        (∀ {u v : Y}, D.Adj u v → X.Adj u.val v.val) ∧
        FiniteOrbits A ∧ FiniteEdgeOrbits A := by
  classical
  obtain ⟨Y, treeY, vs, es, cover⟩ := WNPlane.TreeAction.finite_orbit_subtree tree pres
  let W := X.induce (Y : Set V)
  let o := treeY.connected.nonempty.some
  let D := WNPlane.TreeAction.rooted treeY o
  let A : Action G Y D := WNPlane.TreeAction.action treeY o (fun g _ _ e => pres g e)
  refine ⟨Y, D, A, fun _ _ => rfl, fun {_ _} h => ?_, vs, ?_⟩
  · exact (WNPlane.TreeAction.adjacency treeY o _ _).mp h
  let upper (e : W.Dart) : Upper D :=
    (endpoints D ((WNPlane.TreeAction.adjacency treeY o _ _).mpr e.adj)).choose
  have ends (e : W.Dart) : Ends D (upper e) e.fst e.snd :=
    (endpoints D ((WNPlane.TreeAction.adjacency treeY o _ _).mpr e.adj)).choose_spec
  refine ⟨es.map upper, fun e => ?_⟩
  have adj : D.Adj e.val (D.parent e.val) := Or.inl ⟨e.property, rfl⟩
  obtain ⟨p, hp, g, h, k⟩ := cover _ _ ((WNPlane.TreeAction.adjacency treeY o _ _).mp adj)
  have moved := move_ends A g (ends p)
  change A.act g p.fst = e.val at h
  change A.act g p.snd = D.parent e.val at k
  rw [h, k] at moved
  exact ⟨upper p, List.mem_map.mpr ⟨p, hp, rfl⟩, g, ends_unique D moved (Or.inl ⟨rfl, rfl⟩)⟩

open WellNestedWordProblem.RelativeSurfaceMaps.TreeContraction in
/-- After collapsing edges with nontrivial stabilizer, the one-ended group
fixes a vertex. Its fibre contains an invariant finite-orbit subtree whose
edge stabilizers are all infinite cyclic. -/
theorem one_ended_cyclic_subtree [Group.FG G] {T : Type} {ev : T → G} (m : Marking ev)
    (one : OneEnded ev) (tf : ∀ g : G, IsOfFinOrder g → g = 1)
    (bad : ¬ ∃ H : Subgroup G, H.FiniteIndex ∧ IsFreeGroup H)
    (a : Action G V t) (no : NoInversion a) (nf : ¬ ∃ v, ∀ g, a.act g v = v)
    (cyclic : ∀ x y, t.Adj x y → IsCyclic (Fix a x ⊓ Fix a y : Subgroup G))
    (free : ∀ v, IsFreeGroup (Fix a v)) :
    ∃ (U : Type) (D : Rooted U) (A : Action G U D),
      NoInversion A ∧ FiniteOrbits A ∧ FiniteEdgeOrbits A ∧ (¬ ∃ v, ∀ g, A.act g v = v) ∧
        (∀ x y, D.Adj x y → Nonempty (Multiplicative ℤ ≃* (Fix A x ⊓ Fix A y : Subgroup G))) ∧
        ∀ v, IsFreeGroup (Fix A v) := by
  classical
  let contract : Set (Upper t) := {e | Nontrivial (Fix a e.val ⊓ Fix a (t.parent e.val) : Subgroup G)}
  let inv := contract_nontrivial_edges a
  let Q := action t contract a inv
  have edgeFree : WellNestedWordProblem.BassSerre.EdgeFree Q := by
    intro g e h
    obtain ⟨f, kept, eq⟩ := edge_stabilizers t contract a inv e.edge
    let _ : Subsingleton (Fix a f.val ⊓ Fix a (t.parent f.val) : Subgroup G) :=
      not_nontrivial_iff_subsingleton.mp kept
    have mem : g ∈ Fix a f.val ⊓ Fix a (t.parent f.val) :=
      eq ▸ (show g ∈ Fix Q e.src ⊓ Fix Q e.dst from ⟨congrArg Edge.src h, congrArg Edge.dst h⟩)
    exact congrArg Subtype.val (Subsingleton.elim (⟨g, mem⟩ : (Fix a f.val ⊓ Fix a (t.parent f.val) :
      Subgroup G)) 1)
  obtain ⟨o, hold⟩ := edge_free_fixed_vertex m one tf bad (no_inversion t contract a inv no) edgeFree
  let S := {x | project t contract x = o}
  let X := (graph t).induce S
  let _ : MulAction G S := {
    smul := fun g x => ⟨a.act g x.val, by
      change project t contract (a.act g x.val) = o
      rw [← project_equivariant t contract a inv, show project t contract x.val = o from x.property]
      exact hold g⟩
    one_smul := fun x => Subtype.ext (a.unit x.val)
    mul_smul := fun g h x => Subtype.ext (a.mul g h x.val) }
  have pres : WNPlane.TreeAction.Preserves G X := fun g _ _ h => a.edge g h
  obtain ⟨Y, D, A, act, adj, vs, es⟩ := fg_subtree_action (contraction_fibre_tree contract o) pres
  let val (v : Y) := v.val.val
  have equivariant (g : G) (v : Y) : val (A.act g v) = a.act g (val v) :=
    congrArg Subtype.val (act g v)
  have injective : Function.Injective val := fun _ _ h => Subtype.ext (Subtype.ext h)
  have vertex (x : Y) : Fix A x = Fix a (val x) := by
    ext g
    exact ⟨fun h => (equivariant g x).symm.trans (congrArg val h),
      fun h => injective ((equivariant g x).trans h)⟩
  refine ⟨Y, D, A, ?_, vs, es, ?_, ?_, fun v => (vertex v).symm ▸ free (val v)⟩
  · intro g u v edge left right
    exact no g (val u) (val v) (adj edge)
      ((equivariant g u).symm.trans (congrArg val left))
      ((equivariant g v).symm.trans (congrArg val right))
  · rintro ⟨v, fixed⟩
    exact nf ⟨val v, fun g => (equivariant g v).symm.trans (congrArg val (fixed g))⟩
  · intro u v edge
    have old : t.Adj (val u) (val v) := adj edge
    have same : project t contract (val u) = project t contract (val v) :=
      u.val.property.trans v.val.property.symm
    obtain ⟨e, ends⟩ := endpoints t old
    have collapsed : e ∈ contract := by
      by_contra kept
      have qedge := remains t contract e kept
      have neq : project t contract e.val ≠ project t contract (t.parent e.val) :=
        (show (graph (tree t contract)).Adj _ _ from qedge).ne
      rcases ends with ⟨h, k⟩ | ⟨h, k⟩
      · exact neq ((congrArg (project t contract) h).trans (same.trans (congrArg (project t contract) k).symm))
      · exact neq ((congrArg (project t contract) h).trans (same.symm.trans (congrArg (project t contract) k).symm))
    have live : Nontrivial (Fix a (val u) ⊓ Fix a (val v) : Subgroup G) := by
      rcases ends with ⟨h, k⟩ | ⟨h, k⟩
      · exact h ▸ k ▸ collapsed
      · rw [inf_comm]
        exact h ▸ k ▸ collapsed
    rw [vertex u, vertex v]
    let E := Fix a (val u) ⊓ Fix a (val v)
    let _ : Nontrivial E := live
    let _ : IsCyclic E := cyclic _ _ old
    let _ : Infinite E := by
      obtain ⟨z, ne⟩ := exists_ne (1 : E)
      have torsionFree := torsionfree_preimage tf E.subtype E.subtype_injective
      exact Infinite.of_injective (fun n : ℤ => z ^ n)
        (injective_zpow_iff_not_isOfFinOrder.mpr (fun h => ne (torsionFree z h)))
    obtain ⟨z, gen⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic E)
    exact ⟨intEquivOfZPowersEqTop z gen⟩

/-- The internal-vertex case of the hierarchy. Restrict to the one-ended
subgroup supplied by Grushko, then apply the free-vertex obstruction. -/
theorem free_vertex_hierarchy_obstruction [Group.FG G]
    (surfaces : WellNestedWordProblem.RelativeSurfaceMaps.Relative.Existence)
    (wp : HasWellNestedWordProblem G) (tf : ∀ g : G, IsOfFinOrder g → g = 1)
    (bad : ¬ ∃ H : Subgroup G, H.FiniteIndex ∧ IsFreeGroup H)
    (a : Action G V t) (no : NoInversion a)
    (cyclic : ∀ x y, t.Adj x y → IsCyclic (Fix a x ⊓ Fix a y : Subgroup G))
    (free : ∀ v, IsFreeGroup (Fix a v)) : False := by
  obtain ⟨J, _, f, inj, fg, _, lang, jt, jbad, ends⟩ := torsionfree_one_ended wp tf bad
  let _ := fg
  let B : Action J V t := {
    act := fun g v => a.act (f g) v
    unit := fun v => by
      change a.act (f 1) v = v
      rw [map_one]
      exact a.unit v
    mul := fun g h v => by
      change a.act (f (g * h)) v = _
      rw [map_mul]
      exact a.mul (f g) (f h) v
    edge := fun g _ _ h => a.edge (f g) h }
  let sub (x : V) : Fix B x →* Fix a x :=
    { toFun := fun g => ⟨f g.val, g.property⟩
      map_one' := Subtype.ext f.map_one
      map_mul' := fun g h => Subtype.ext (f.map_mul g.val h.val) }
  have injective (x : V) : Function.Injective (sub x) :=
    fun _ _ h => Subtype.ext (inj (congrArg Subtype.val h))
  have jfree (x : V) : IsFreeGroup (Fix B x) := by
    let _ := free x
    exact IsFreeGroup.ofMulEquiv (MonoidHom.ofInjective (injective x)).symm
  have jnf : ¬ ∃ v, ∀ g, B.act g v = v := by
    rintro ⟨v, hold⟩
    let _ := jfree v
    let f : J →* Fix B v := {
      toFun := fun g => ⟨g, hold g⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
    have inj : Function.Injective f := fun _ _ eq => congrArg Subtype.val eq
    let _ : IsFreeGroup J := IsFreeGroup.ofMulEquiv (MonoidHom.ofInjective inj).symm
    exact jbad ⟨⊤, inferInstance, IsFreeGroup.ofMulEquiv Subgroup.topEquiv.symm⟩
  have jcyclic (x y : V) (edge : t.Adj x y) : IsCyclic (Fix B x ⊓ Fix B y : Subgroup J) := by
    let _ := cyclic x y edge
    let p : (Fix B x ⊓ Fix B y : Subgroup J) →* (Fix a x ⊓ Fix a y : Subgroup G) :=
      { toFun := fun g => ⟨f g.val, g.property⟩
        map_one' := Subtype.ext f.map_one
        map_mul' := fun g h => Subtype.ext (f.map_mul g.val h.val) }
    exact isCyclic_of_injective p (fun _ _ eq => Subtype.ext (inj (congrArg Subtype.val eq)))
  obtain ⟨T, ev, ⟨mm⟩⟩ := WNPlane.fg_marking J
  let m := TreeAdjoiningLanguages.MonoidWordMarking.symmetrize mm
  obtain ⟨U, D, A, _, vs, es, nf, circle, allFree⟩ :=
    one_ended_cyclic_subtree m (ends m) jt jbad B (fun g => no (f g)) jnf jcyclic jfree
  apply WellNestedWordProblem.RelativeSurfaceMaps.Relative.free_vertex_obstruction (a := A) surfaces m
    ((hasWellNestedWordProblem_iff_isWellNestedMCFL (TreeAdjoiningLanguages.MonoidWordMarking.ofSymmetric m)).mp lang) (ends m) jt
    (fun h => jbad ((WellNestedWordProblem.FreeIndex.isVirtuallyFree_iff_exists_finiteIndex_and_isFreeGroup J).mp h)) vs es nf _ allFree
  intro x y edge
  obtain ⟨e⟩ := circle x y edge
  refine ⟨e.trans ?_⟩
  -- Both stabilizer models consist of the same elements, with the same multiplication.
  exact {
    toFun := fun g => ⟨g.val, g.property⟩
    invFun := fun g => ⟨g.val, g.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_mul' := fun _ _ => rfl }

end WellNestedWordProblem.Classification

#print axioms WellNestedWordProblem.Classification.one_ended_cyclic_subtree
#print axioms WellNestedWordProblem.Classification.free_vertex_hierarchy_obstruction

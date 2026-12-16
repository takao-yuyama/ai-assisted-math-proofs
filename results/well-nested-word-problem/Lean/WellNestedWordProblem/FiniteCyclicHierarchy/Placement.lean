import WellNestedWordProblem.FiniteCyclicHierarchy.State
import WellNestedWordProblem.FiniteCyclicHierarchy.EndStabilizers

/-! Place the vertices of the complex at points or ends of the tree.
For an elliptic cyclic stabilizer, give priority to a cylinder center
it fixes. At any chosen ordinary vertex, its intersection with each
incident edge group is trivial. -/

namespace WellNestedWordProblem.FiniteCyclicHierarchy

variable {G : Type} [Group G] (P : ActionComplex G) (S : ResolutionTree G)

local instance instMulActionV_wNCyclicHierarchyPlacement : MulAction G P.V := P.action
local instance instMulActionV_wNCyclicHierarchyPlacement_1 : MulAction G S.V := S.vertexAction
local instance instMulActionOrientation_wNCyclicHierarchyPlacement : MulAction G S.Orientation := S.orientationAction

private def SafeAnchor (x : P.V) (m : S.V) : Prop :=
  (∀ g : G, g • x = x → g • m = m) ∧
    (¬ S.special m → ∀ y, S.graph.Adj m y → ∀ g : G, g • x = x → g • y = y → g = 1)

private structure Suitable (x : P.V) (o : S.Orientation) : Prop where
  safe : ∀ m, o.Sink m → SafeAnchor P S x m
  live : (∀ m, ¬ o.Sink m) → ∃ g : G, g ≠ 1 ∧ g • x = x

private theorem safe_anchor (x : P.V)
    (elliptic : ∃ m : S.V, ∀ g : G, g • x = x → g • m = m) :
    ∃ m, SafeAnchor P S x m := by
  by_cases special : ∃ m : S.V, S.special m ∧ ∀ g : G, g • x = x → g • m = m
  · obtain ⟨m, atCenter, fixed⟩ := special
    exact ⟨m, fixed, fun ordinary => (ordinary atCenter).elim⟩
  · obtain ⟨m, fixed⟩ := elliptic
    refine ⟨m, fixed, fun ordinary y adj g atX atY => ?_⟩
    by_cases specialY : S.special y
    · by_contra nonidentity
      apply special
      refine ⟨y, specialY, fun h atXh => ?_⟩
      let K := MulAction.stabilizer G x
      let _ := P.cyclicVertices x
      let _ : CommGroup K := IsCyclic.commGroup
      have commute : g * h = h * g :=
        congrArg Subtype.val (mul_comm (⟨g, atX⟩ : K) (⟨h, atXh⟩ : K))
      have fixedY' : g • (h • y) = h • y := by
        rw [← mul_smul, commute, mul_smul, atY]
      have next : S.graph.Adj m (h • y) := fixed h atXh ▸ S.preserves h adj
      by_contra different
      exact nonidentity (S.ordinary_turn_free m y (h • y) adj next ordinary
        (Ne.symm different) g (fixed g atX) atY fixedY')
    · exact S.ordinary_edge_free m y adj ordinary specialY g (fixed g atX) atY

private theorem suitable_exists (x : P.V) :
    ∃ A : S.Orientation, Suitable P S x A ∧ ∀ g : G, g • x = x → g • A = A := by
  classical
  by_cases elliptic : ∃ m : S.V, ∀ g : G, g • x = x → g • m = m
  · obtain ⟨m, safe⟩ := safe_anchor P S x elliptic
    let A := TreeOrientation.point S.isTree m
    have sink := TreeOrientation.point_sink S.isTree m
    refine ⟨A, ⟨fun v atV => ?_, fun none => (none m sink).elim⟩, fun g gx => ?_⟩
    · rwa [A.sink_unique S.isTree atV sink]
    · exact (TreeOrientation.smul_point S.preserves S.isTree g m).trans
        (congrArg (TreeOrientation.point S.isTree) (safe.1 g gx))
  · let K := MulAction.stabilizer G x
    obtain ⟨z, generator⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (P.cyclicVertices x)
    let u : G := z.val
    have allPowers (g : K) : ∃ n : ℤ, u ^ n = g.val := by
      have mem : g ∈ Subgroup.zpowers z := by rw [generator]; trivial
      obtain ⟨n, eq⟩ := Subgroup.mem_zpowers_iff.mp mem
      exact ⟨n, congrArg Subtype.val eq⟩
    have fixed (m : S.V) : u • m ≠ m := by
      intro hm
      apply elliptic
      refine ⟨m, fun g gx => ?_⟩
      obtain ⟨n, eq⟩ := allPowers ⟨g, gx⟩
      change u ^ n = g at eq
      rw [← eq]
      exact (MulAction.stabilizer G m).zpow_mem hm n
    let no := S.noInversion u
    let f := (TreeOrientation.graphIso S.preserves u).toHom
    let A := TreeOrientation.towardImage S.isTree f fixed no
    have noSink (m : S.V) : ∃ y, A.forward m y :=
      TreeOrientation.toward_image_no_sink S.isTree f fixed no m
    refine ⟨A, ⟨fun m sink => ?_, fun _ => ?_⟩, fun g gx => ?_⟩
    · obtain ⟨y, goes⟩ := noSink m
      exact (sink y goes).elim
    · refine ⟨u, fun trivial => fixed S.tree.root (trivial ▸ one_smul G _), z.property⟩
    · have holds : u • A = A := TreeOrientation.smul_toward_image S.preserves S.isTree u fixed no
      obtain ⟨n, eq⟩ := allPowers ⟨g, gx⟩
      change u ^ n = g at eq
      rw [← eq]
      exact (MulAction.stabilizer G A).zpow_mem holds n

private theorem suitable_smul {x : P.V} {A : S.Orientation}
    (accept : Suitable P S x A) (g : G) : Suitable P S (g • x) (g • A) := by
  have forwarded (m y : S.V) :
      (g • A).forward m y ↔ A.forward (g⁻¹ • m) (g⁻¹ • y) := by
    simpa only [smul_inv_smul] using TreeOrientation.smul_forward_iff S.preserves g A (g⁻¹ • m) (g⁻¹ • y)
  have sinkBack {m : S.V} (sink : (g • A).Sink m) : A.Sink (g⁻¹ • m) := by
    intro n step
    apply sink (g • n)
    exact (forwarded _ _).mpr (by simpa only [inv_smul_smul] using step)
  have sinkForward {m : S.V} (sink : A.Sink m) : (g • A).Sink (g • m) := by
    intro y step
    apply sink (g⁻¹ • y)
    simpa only [inv_smul_smul] using (forwarded _ _).mp step
  constructor
  · intro m sink
    have old := accept.safe (g⁻¹ • m) (sinkBack sink)
    have conjugate (h : G) (holds : h • (g • x) = g • x) : (g⁻¹ * h * g) • x = x := by
      rw [mul_smul, mul_smul, holds, inv_smul_smul]
    constructor
    · intro h holds
      have eq := old.1 (g⁻¹ * h * g) (conjugate h holds)
      rw [mul_smul, mul_smul, smul_inv_smul] at eq
      simpa only [smul_inv_smul] using (inv_smul_eq_iff (g := g)).mp eq
    · intro ordinary y adj h holds fixed
      have oldOrdinary : ¬ S.special (g⁻¹ • m) := by
        intro special
        have moved := S.special_preserved g _ special
        change S.special (g • (g⁻¹ • m)) at moved
        exact ordinary (by simpa only [smul_inv_smul] using moved)
      have oldFixed : (g⁻¹ * h * g) • (g⁻¹ • y) = g⁻¹ • y := by
        rw [mul_smul, mul_smul, smul_inv_smul, fixed]
      have kill := old.2 oldOrdinary (g⁻¹ • y) (S.preserves g⁻¹ adj) (g⁻¹ * h * g)
        (conjugate h holds) oldFixed
      have eq := congrArg (fun k : G => g * k * g⁻¹) kill
      simpa [mul_assoc] using eq
  · intro no
    obtain ⟨h, nonidentity, fixed⟩ := accept.live (fun m sink => no (g • m) (sinkForward sink))
    refine ⟨g * h * g⁻¹, fun eq => ?_, ?_⟩
    · apply nonidentity
      have e := congrArg (fun k : G => g⁻¹ * k * g) eq
      simpa [mul_assoc] using e
    · rw [mul_smul, inv_smul_smul, mul_smul, fixed]

private theorem equivariant_suitable :
    ∃ route : P.V → S.Orientation, (∀ x, Suitable P S x (route x)) ∧
      ∀ (g : G) (x : P.V), route (g • x) = g • route x := by
  classical
  let Q := MulAction.orbitRel.Quotient G P.V
  let orbit (x : P.V) : Q := Quotient.mk _ x
  let repr (o : Q) := o.out
  have reaches (x : P.V) : ∃ g : G, g • repr (orbit x) = x :=
    MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp
      (Quotient.exact (Quotient.out_eq (orbit x)).symm))
  choose move reaches_eq using reaches
  choose site accept fix using fun o : Q => suitable_exists P S (repr o)
  let route (x : P.V) := move x • site (orbit x)
  refine ⟨route, fun x => ?_, fun g x => ?_⟩
  · have transported := suitable_smul P S (accept (orbit x)) (move x)
    change Suitable P S (move x • repr (orbit x)) (route x) at transported
    rwa [reaches_eq x] at transported
  · have sameOrbit : orbit (g • x) = orbit x := Quotient.sound
      (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩))
    let a := move x
    let b := move (g • x)
    let r := repr (orbit x)
    have ax : a • r = x := reaches_eq x
    have bx : b • r = g • x := by simpa only [b, r, ← sameOrbit] using reaches_eq (g • x)
    have turns : (b⁻¹ * g * a) • r = r := by
      rw [mul_smul, mul_smul, ax, ← bx, inv_smul_smul]
    have eq := fix (orbit x) _ turns
    change (b⁻¹ * g * a) • site (orbit x) = site (orbit x) at eq
    change b • site (orbit (g • x)) = g • (a • site (orbit x))
    rw [sameOrbit]
    have transported := congrArg (b • ·) eq.symm
    simpa only [mul_smul, smul_inv_smul] using transported

structure Placement where
  route : P.V → S.Orientation
  equivariant : ∀ (g : G) (x : P.V), route (g • x) = g • route x
  safe : ∀ x m, (route x).Sink m → SafeAnchor P S x m
  separated_ends : ∀ x y, P.complex.graph.Adj x y → route x = route y → ∃ m, (route x).Sink m

theorem placement_exists (directions : CyclicDirections G) (tf : ∀ g : G, IsOfFinOrder g → g = 1) :
    Nonempty (Placement P S) := by
  classical
  obtain ⟨route, accept, equivariant⟩ := equivariant_suitable P S
  refine ⟨⟨route, equivariant, fun x => (accept x).safe, ?_⟩⟩
  intro x y edge same
  by_contra none
  have noSink : ∀ m, ¬ (route x).Sink m := fun m h => none ⟨m, h⟩
  obtain ⟨g, gn, gx⟩ := (accept x).live noSink
  obtain ⟨h, hn, hy⟩ := (accept y).live (same ▸ noSink)
  have gFix : g • route x = route x := (equivariant g x).symm.trans (congrArg route gx)
  have hFix : h • route x = route x := by rw [same, ← equivariant h y, hy]
  have fullyDirected (m : S.V) : ∃ n, (route x).forward m n := by
    by_contra none
    exact noSink m (fun n arrow => none ⟨n, arrow⟩)
  have commute := S.commute_of_fixed_end (route x) fullyDirected g h gFix hFix
  obtain ⟨i, j, powers, live⟩ := common_nonidentity_power directions tf gn hn commute
  have fixX : g ^ i • x = x := (MulAction.stabilizer G x).zpow_mem gx i
  have fixY : h ^ j • y = y := (MulAction.stabilizer G y).zpow_mem hy j
  exact live (P.freeEdges (g ^ i) edge fixX (powers.symm ▸ fixY))

end WellNestedWordProblem.FiniteCyclicHierarchy

#print axioms WellNestedWordProblem.FiniteCyclicHierarchy.placement_exists

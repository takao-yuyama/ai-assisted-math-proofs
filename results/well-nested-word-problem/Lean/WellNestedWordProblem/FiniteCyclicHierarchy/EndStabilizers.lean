import WellNestedWordProblem.FiniteCyclicHierarchy.CylinderTree
import WellNestedWordProblem.FiniteCyclicHierarchy.OrientationAction
import WNGeometryRootedPaths

/-! An end of the resolution tree has commuting stabilizer. Two elements
preserving its orientation act by shifts on the same forward ray, hence
their commutator fixes a turn away from the cylinder centers. -/

namespace WellNestedWordProblem.FiniteCyclicHierarchy

open MullerSchupp.GroupTree WellNestedWordProblem.Geometry.TreeSplitting
attribute [local instance] WNPlane.projectInstance

namespace ResolutionTree

variable {G : Type} [Group G] (S : ResolutionTree G)

@[instance_reducible] def vertexAction : MulAction G S.V :=
  WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.vertexMulAction S.action

abbrev graph := WellNestedWordProblem.Geometry.TreeSplitting.graph S.tree

abbrev Orientation := TreeOrientation S.graph

theorem isTree : S.graph.IsTree := WellNestedWordProblem.Geometry.TreeSplitting.is_tree S.tree

theorem preserves : let _ := S.vertexAction
    ∀ (g : G) ⦃x y : S.V⦄, S.graph.Adj x y → S.graph.Adj (g • x) (g • y) :=
  S.action.edge

@[instance_reducible] def orientationAction : MulAction G S.Orientation :=
  let _ := S.vertexAction
  TreeOrientation.mulAction S.preserves

theorem commute_of_fixed_end (A : S.Orientation)
    (live : ∀ x, ∃ y, A.forward x y) :
    let _ := S.orientationAction
    ∀ g h : G, g • A = A → h • A = A → Commute g h := by
  dsimp only
  let _ := S.vertexAction
  let _ := S.orientationAction
  intro g h holdG holdH
  let o := S.tree.root
  let r := A.ray o
  have step (n : ℕ) : A.forward (r n) (r (n + 1)) := by
    obtain ⟨v, arrow⟩ := live (r n)
    simpa only [r, A.ray_succ, A.next_eq arrow] using arrow
  have shift (s : G) (hold : s • A = A) : ∃ i j, ∀ n, s • r (i + n) = r (j + n) := by
    have natural (u : S.V) : s • A.next u = A.next (s • u) := by
      obtain ⟨v, arrow⟩ := live u
      have moved := (TreeOrientation.smul_forward_iff S.preserves s A u v).mpr arrow
      rw [show s • A = A from hold] at moved
      rw [A.next_eq arrow, A.next_eq moved]
    have map (u : S.V) (n : ℕ) : s • A.ray u n = A.ray (s • u) n := by
      induction n with
      | zero => rfl
      | succ n ih => rw [A.ray_succ, A.ray_succ, natural, ih]
    obtain ⟨i, j, atSame⟩ := A.rays_meet S.isTree (s • o) o
    refine ⟨i, j, fun n => ?_⟩
    dsimp only [r]
    rw [map, A.ray_add (s • o), A.ray_add o, atSame]
  obtain ⟨i, j, gShift⟩ := shift g holdG
  obtain ⟨k, l, hShift⟩ := shift h holdH
  have agree (n : ℕ) : (g * h) • r (i + k + n) = (h * g) • r (i + k + n) := by
    have gh : (g * h) • r (i + k + n) = r (j + l + n) := by
      rw [mul_smul, show i + k + n = k + (i + n) by omega, hShift,
        show l + (i + n) = i + (l + n) by omega, gShift, Nat.add_assoc]
    have hg : (h * g) • r (i + k + n) = r (j + l + n) := by
      rw [mul_smul, Nat.add_assoc i k n, gShift, show j + (k + n) = k + (j + n) by omega,
        hShift, show l + (j + n) = j + l + n by omega]
    exact gh.trans hg.symm
  let d := (h * g)⁻¹ * (g * h)
  have fixes (n : ℕ) : d • r (i + k + n) = r (i + k + n) := by
    change ((h * g)⁻¹ * (g * h)) • r (i + k + n) = r (i + k + n)
    rw [mul_smul, agree, inv_smul_smul]
  have no_back (n : ℕ) : r n ≠ r (n + 2) := by
    intro back
    apply (A.opposite (A.adjacent (step n))).mp (step n)
    exact back.symm ▸ step (n + 1)
  let x := r (i + k)
  let y := r (i + k + 1)
  let z := r (i + k + 2)
  let w := r (i + k + 3)
  have xy : S.tree.Adj x y := A.adjacent (step (i + k))
  have yz : S.tree.Adj y z := A.adjacent (step (i + k + 1))
  have zw : S.tree.Adj z w := A.adjacent (step (i + k + 2))
  have killed : d = 1 := by
    by_cases specialY : S.special y
    · exact S.ordinary_turn_free z y w yz.symm zw (S.special_independent y z yz specialY)
        (no_back (i + k + 1)) d (fixes 2) (fixes 1) (fixes 3)
    · exact S.ordinary_turn_free y x z xy.symm yz specialY (no_back (i + k)) d
        (fixes 1) (fixes 0) (fixes 2)
  change g * h = h * g
  calc
    g * h = (h * g) * d := by dsimp [d]; group
    _ = h * g := by rw [killed, mul_one]

end ResolutionTree

theorem common_nonidentity_power {G : Type} [Group G] (D : CyclicDirections G)
    (tf : ∀ g : G, IsOfFinOrder g → g = 1) {g h : G} (gLive : g ≠ 1) (hLive : h ≠ 1)
    (commute : Commute g h) : ∃ i j : ℤ, g ^ i = h ^ j ∧ g ^ i ≠ 1 := by
  let _ := D.action
  obtain ⟨p, hp, _⟩ := D.unique h hLive
  let K := MulAction.stabilizer G p
  let _ := D.cyclic p
  let a : K := ⟨g, D.fixes_of_commute hLive hp commute⟩
  let b : K := ⟨h, hp⟩
  obtain ⟨z, top⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (D.cyclic p)
  have ha : a ∈ Subgroup.zpowers z := by rw [top]; trivial
  have hb : b ∈ Subgroup.zpowers z := by rw [top]; trivial
  obtain ⟨i, pi⟩ := Subgroup.mem_zpowers_iff.mp ha
  obtain ⟨j, pj⟩ := Subgroup.mem_zpowers_iff.mp hb
  have pa : (z : G) ^ i = g := congrArg Subtype.val pi
  have pb : (z : G) ^ j = h := congrArg Subtype.val pj
  have jLive : j ≠ 0 := fun eq => hLive (by simpa only [eq, zpow_zero] using pb.symm)
  refine ⟨j, i, ?_, ?_⟩
  · rw [← pa, ← pb, ← zpow_mul, ← zpow_mul, mul_comm i j]
  · have injective := injective_zpow_iff_not_isOfFinOrder.mpr (fun finite => gLive (tf _ finite))
    exact fun eq => jLive (injective (eq.trans (zpow_zero g).symm))

end WellNestedWordProblem.FiniteCyclicHierarchy

#print axioms WellNestedWordProblem.FiniteCyclicHierarchy.ResolutionTree.commute_of_fixed_end
#print axioms WellNestedWordProblem.FiniteCyclicHierarchy.common_nonidentity_power

import WellNestedWordProblem.RelativeSurfaceMaps.CylinderPersistentTips
import WellNestedWordProblem.RelativeSurfaceMaps.EdgeSupport

namespace WellNestedWordProblem.BassSerre.Cylinders
open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WellNestedWordProblem.BassSerre.CyclicVertex WNPlane.FreeFactors
open WellNestedMCFG MullerSchupp.GrammarDifferences TreeAdjoiningLanguages.MonoidWordMarking
open WellNestedWordProblem.RelativeSurfaceMaps.CyclicDirections
attribute [local instance] WNPlane.projectInstance

variable {G V T : Type} [Group G] {t : Rooted V} {a : Action G V t} {ev : T → G}
variable (live : LiveEdges a) (cyclic : CyclicEdges a)
variable (m : Marking ev) (wp : IsWellNestedMCFL {w | read ev w = 1})
local notation "D" => Cylinders.tree t (Cylinders.direction live)
local notation "A" => cylinderAction live cyclic m wp
variable (v : V) (branch : ¬ Pruning.Terminal (Cylinders.tree t (Cylinders.direction live)) (.inl v))

def leftVertex (x : V) (hx : ¬ Pruning.Terminal (Cylinders.tree t (Cylinders.direction live)) (.inl x)) :
    CoreNode live v branch := ⟨⟨.inl x, hx⟩, trivial⟩

def precenter (c : Center t (Cylinders.direction live)) :
    keepOld live := ⟨.inr c, trivial⟩

include cyclic m wp v branch in
theorem surviving_center (tf : ∀ x : G, IsOfFinOrder x → x = 1)
    (fin : FiniteEdgeOrbits a) (leafless : ∀ z, ¬ Pruning.Terminal t z)
    (c : Center t (Cylinders.direction live)) :
    ∃ x : CoreNode live v branch, x.val.val = .inr c := by
  obtain ⟨p, q, ne, pHit, qHit, hp, hq⟩ := two_persistent_tips live cyclic m wp tf fin leafless c
  let x : keepOld live := ⟨.inl p, hp⟩
  let y : keepOld live := ⟨.inl q, hq⟩
  let z := precenter live c
  have adjacent (w : keepOld live) (d : V) (at_ : w.val = .inl d)
      (h : Touches t (Cylinders.direction live) d c) : (trimmed live v branch).Adj z w := by
    apply (Pruning.adj (keepOld live) (occupiedOld live v branch) (cutOld live) z w).mpr
    rw [at_]
    exact ((mixed t (Cylinders.direction live) ..).mpr h).symm
  have stays : ¬ Pruning.Terminal (trimmed live v branch) z := fun dead =>
    ne (Sum.inl.inj (congrArg Subtype.val (dead x y (adjacent x p rfl pHit)
      (adjacent y q rfl qHit))))
  exact ⟨⟨z, stays⟩, rfl⟩

include cyclic m wp v branch in
/-- Passing to the pruned tree of cylinders retains every original
edge direction in a leafless tree. The surviving edge may have a
different cyclic subgroup with the same cyclic centralizer. -/
theorem core_preserves_support (tf : ∀ x : G, IsOfFinOrder x → x = 1)
    (centralizers : ∀ x : G, x ≠ 1 → IsCyclic (Subgroup.centralizer ({x} : Set G)))
    (fin : FiniteEdgeOrbits a) (leafless : ∀ z, ¬ Pruning.Terminal t z) :
    edgeSupport a ⊆ edgeSupport (coreAction live cyclic m wp v branch) := by
  rintro name ⟨e, g, nz, fixed, rfl⟩
  obtain ⟨u, ends⟩ := endpoints t e.edge
  let c := cylinder t (Cylinders.direction live) u
  have rim : g ∈ Rim (a := a) (downward u) := by
    change g ∈ Fix a u.val ⊓ Fix a (t.parent u.val)
    rcases ends with ⟨l, r⟩ | ⟨l, r⟩
    · rw [r,l]
      exact fixed
    · rw [r,l]
      exact ⟨fixed.2,fixed.1⟩
  have center : g ∈ Fix A (.inr c) :=
    congrArg Sum.inr (rim_fixes_center live cyclic (WNPlane.no_plane m wp) u rim)
  obtain ⟨p, q, ne, touch, _, keep, _⟩ := two_persistent_tips live cyclic m wp tf fin leafless c
  obtain ⟨right, hr⟩ := surviving_center live cyclic m wp v branch tf fin leafless c
  let left := leftVertex live v branch p keep
  have edge : (core live v branch).Adj left right := by
    apply (core_adj live v branch left right).mpr
    rw [hr]
    exact (mixed t (Cylinders.direction live) ..).mpr touch
  obtain ⟨h, hi, at_⟩ := seam_live live cyclic m wp p c touch
  have hne : h ≠ 1 := fun eq => (WNPlane.MapDirections.infinite_iff h).mp hi (eq ▸ IsOfFinOrder.one)
  let K := Fix A (.inr c)
  let _ : IsCyclic K := center_cyclic live cyclic m wp tf c
  let _ : CommGroup K := IsCyclic.commGroup
  have comm : Commute h g :=
    congrArg Subtype.val (mul_comm (⟨h, at_.2⟩ : K) (⟨g, center⟩ : K))
  refine ⟨⟨left, right, edge⟩, h, hne, ?_, same_direction centralizers hne nz comm⟩
  change h ∈ Fix (coreAction live cyclic m wp v branch) left ⊓
    Fix (coreAction live cyclic m wp v branch) right
  rw [core_fix, core_fix, hr]
  exact at_

#print axioms core_preserves_support
end WellNestedWordProblem.BassSerre.Cylinders

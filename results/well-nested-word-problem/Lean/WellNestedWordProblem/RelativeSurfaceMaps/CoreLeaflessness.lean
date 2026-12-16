import WellNestedWordProblem.RelativeSurfaceMaps.CoreSupportPreservation
import WellNestedWordProblem.RelativeSurfaceMaps.CylinderEllipticity

namespace WellNestedWordProblem.BassSerre.Cylinders
open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WellNestedWordProblem.BassSerre.CyclicVertex WNPlane.FreeFactors WellNestedWordProblem.BassSerre.Pruning
open WellNestedMCFG MullerSchupp.GrammarDifferences TreeAdjoiningLanguages.MonoidWordMarking
attribute [local instance] WNPlane.projectInstance

variable {G V T : Type} [Group G] {t : Rooted V} {a : Action G V t} {ev : T → G}
variable (live : LiveEdges a) (cyclic : CyclicEdges a)
variable (m : Marking ev) (wp : IsWellNestedMCFL {w | read ev w = 1})
local notation "D" => Cylinders.tree t (Cylinders.direction live)
local notation "A" => cylinderAction live cyclic m wp
variable (v : V) (branch : ¬ Terminal (Cylinders.tree t (Cylinders.direction live)) (.inl v))
local notation "C" => coreAction live cyclic m wp v branch

include cyclic m wp v branch in
/-- Starting from a leafless tree, the retained old vertices and
cylinder centers still have degree at least two. -/
theorem core_leafless (tf : ∀ x : G, IsOfFinOrder x → x = 1)
    (fin : FiniteEdgeOrbits a) (leafless : ∀ z, ¬ Terminal t z) :
    ∀ x : CoreNode live v branch, ¬ Terminal (core live v branch) x := by
  intro x terminal
  cases eq : x.val.val with
  | inl u =>
    have not_ : ¬ Terminal D (.inl u) := by
      have h := x.val.property
      rw [eq] at h
      exact h
    obtain ⟨y, z, ne, hy, hz⟩ := Pruning.branch (t := Cylinders.tree t (Cylinders.direction live)) (.inl u) not_
    obtain ⟨_, c, _, rfl⟩ | ⟨_, _, bad, _⟩ := bipartite t (Cylinders.direction live) hy
    · obtain ⟨_, d, _, rfl⟩ | ⟨_, _, bad, _⟩ := bipartite t (Cylinders.direction live) hz
      · obtain ⟨p, hp⟩ := surviving_center live cyclic m wp v branch tf fin leafless c
        obtain ⟨q, hq⟩ := surviving_center live cyclic m wp v branch tf fin leafless d
        have e₁ : (core live v branch).Adj x p := (core_adj live v branch x p).mpr (by rw [eq,hp];exact hy)
        have e₂ : (core live v branch).Adj x q := (core_adj live v branch x q).mpr (by rw [eq,hq];exact hz)
        have same := congrArg (fun y : CoreNode live v branch => y.val.val) (terminal _ _ e₁ e₂)
        exact ne (hp.symm.trans (same.trans hq))
      · cases bad
    · cases bad
  | inr c =>
    obtain ⟨p,q,ne,hp,hq⟩ := core_stars live v branch eq
    exact ne (terminal p q hp hq)

include cyclic m wp v branch in
theorem core_elliptic_iff (no : NoInversion a) (tf : ∀ x : G, IsOfFinOrder x → x = 1)
    (fin : FiniteEdgeOrbits a) (leafless : ∀ z, ¬ Terminal t z) (H : Subgroup G) :
    WellNestedWordProblem.RelativeSurfaceMaps.Refinement.Elliptic C H ↔ WellNestedWordProblem.RelativeSurfaceMaps.Refinement.Elliptic a H := by
  change (∃ x, H ≤ Fix C x) ↔ ∃ x, H ≤ Fix a x
  rw [←cylinder_elliptic_iff live cyclic m wp no tf H]
  constructor
  · rintro ⟨x, h⟩
    refine ⟨x.val.val, ?_⟩
    rwa [←core_fix live cyclic m wp v branch x]
  · rintro ⟨x, hx⟩
    rcases x with u | c
    · by_cases keep : ¬ Terminal D (.inl u)
      · let z := leftVertex live v branch u keep
        exact ⟨z, (core_fix live cyclic m wp v branch z).symm ▸ hx⟩
      · have term : Terminal D (.inl u) := by simpa using keep
        obtain ⟨e, _, _, hit, _⟩ := Pruning.branch u (leafless u)
        let c := cylinder t (Cylinders.direction live) (endpoints t hit).choose
        have touches : Touches t (Cylinders.direction live) u c := by
          rcases (endpoints t hit).choose_spec with ⟨l,_⟩|⟨_,l⟩
          · exact ⟨_,rfl,Or.inl l.symm⟩
          · exact ⟨_,rfl,Or.inr l.symm⟩
        have edge : (D).Adj (.inl u) (.inr c) := (mixed t (Cylinders.direction live) ..).mpr touches
        obtain ⟨z,eq⟩ := surviving_center live cyclic m wp v branch tf fin leafless c
        refine ⟨z,?_⟩
        rw [core_fix live cyclic m wp v branch z,eq]
        intro g hg
        have geom := (A).edge g edge
        rw [show (A).act g (.inl u) = .inl u from hx hg] at geom
        exact term _ _ geom edge
    · obtain ⟨z,eq⟩ := surviving_center live cyclic m wp v branch tf fin leafless c
      refine ⟨z,?_⟩
      rwa [core_fix live cyclic m wp v branch z,eq]

#print axioms core_leafless
#print axioms core_elliptic_iff
end WellNestedWordProblem.BassSerre.Cylinders

import MullerSchuppStructure
import GroupTreeSubdivision

/-! From a context-free word problem to a cocompact action without edge
inversions on a tree with finite vertex stabilizers. -/
namespace MullerSchupp.Action
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.NestedWallTree MullerSchupp.GroupTreeSubdivision MullerSchupp.GroupTree
variable {G W : Type} [GroupLaw G] {S : System G W} (I : Invariant S)
local infixl:70 " ⋆ " => GroupLaw.mul
local prefix:max "ι" => GroupLaw.inv
local notation "𝟙" => GroupLaw.one

def Carries (u : Upper (tree S)) (w : W) := FlipsAt S u.val ((tree S).parent u.val) w

omit [GroupLaw G] in
theorem carries (u : Upper (tree S)) : ∃w, Carries u w := by
  obtain ⟨w,one,zero,other⟩ := parent_down S u.property
  refine ⟨w,?_,other⟩
  change u.val.ori w≠(parent S u.val).ori w
  simp [one,zero]

omit [GroupLaw G] in
theorem flip_swap {p q : Vertex S} {w : W} (h : FlipsAt S p q w) : FlipsAt S q p w :=
  ⟨h.1.symm,fun v ne => (h.2 v ne).symm⟩

omit [GroupLaw G] in
theorem carries_unique {u v : Upper (tree S)} {w : W} (one : Carries u w) (two : Carries v w) : u=v := by
  rcases edge_unique S one two with equal | crossed
  · exact Subtype.ext equal
  · rcases edge_unique S (flip_swap one) two with reverse | same
    · exact False.elim (no_cycle (tree S) reverse crossed.symm)
    · have self := (tree S).lower _ u.property
      rw [show (tree S).parent u.val=u.val from same.trans crossed.symm] at self
      omega

theorem moved_carries (g : G) {u : Upper (tree S)} {w : W} (h : Carries u w) :
    Carries (moveEdge (action I) g u) (pull I (ι g) w) := by
  have transported := moved_flip I g h
  rcases moveEdge_spec (action I) g u with ⟨one,two⟩ | ⟨one,two⟩
  · unfold Carries; rw [two,one]; exact transported
  · unfold Carries; rw [two,one]; exact flip_swap transported

theorem finite_edge_orbits (fin : WallOrbits I) : FiniteEdgeOrbits (action I) := by
  classical
  obtain ⟨ws,orbit⟩ := fin
  let hasEdge (w : W) := ∃c : Upper (tree S), Carries c w
  let edges (w : W) := if h : hasEdge w then [Classical.choose h] else []
  refine ⟨ws.flatMap edges,?_⟩
  intro c
  obtain ⟨w,hc⟩ := carries c
  obtain ⟨v,hv,g,moved⟩ := orbit w
  have translated := moved_carries I (ι g) hc
  rw [MullerSchupp.PathGrowth.inv_invol,moved] at translated
  have existsEdge : hasEdge v := ⟨_,translated⟩
  have equal := carries_unique translated (Classical.choose_spec existsEdge)
  refine ⟨Classical.choose existsEdge,List.mem_flatMap.mpr ⟨v,hv,by simp [edges,existsEdge]⟩,g,?_⟩
  rw [← equal,← moveEdge_mul,GroupLaw.mul_inv,moveEdge_one]

open MullerSchupp.CenterGeometry MullerSchupp.GrammarDifferences MullerSchupp.CayleyCutWalls

theorem cocompact_tree {T : Type} {ev : T → G} (m : Marking ev)
    (cfl : MullerSchupp.CheckedPathLanguages.IsContextFree (fun w => read ev w=𝟙)) :
    ∃ (V : Type) (t : Rooted V) (a : Action G V t),
      NoInversion a ∧ FiniteOrbits a ∧ FiniteStabilizers a ∧ FiniteEdgeOrbits a := by
  obtain ⟨k,separates⟩ := MullerSchupp.Structure.actual_walls m cfl
  let C := MullerSchupp.Structure.selected m k
  let I := invariant C
  let a := action I
  refine ⟨_,subdivided _,subdivide a,no_inversions a,?_,?_,?_⟩
  · exact MullerSchupp.GroupTreeSubdivision.finite_orbits a (finite_action_orbits C m) (finite_edge_orbits I (cofinite C m))
  · exact MullerSchupp.GroupTreeSubdivision.finite_stabilizers a
      (MullerSchupp.NestedWallTree.finite_stabilizers I (MullerSchupp.WallLineCompactness.proper_of_splits m C separates))

  · exact finite_subedges a (finite_edge_orbits I (cofinite C m))

theorem no_inversion_tree {T : Type} {ev : T → G} (m : Marking ev)
    (cfl : MullerSchupp.CheckedPathLanguages.IsContextFree (fun w => read ev w=𝟙)) :
    ∃ (V : Type) (t : Rooted V) (a : Action G V t),
      NoInversion a ∧ FiniteOrbits a ∧ FiniteStabilizers a := by
  obtain ⟨V,t,a,free,orbit,finite,_⟩ := cocompact_tree m cfl
  exact ⟨V,t,a,free,orbit,finite⟩

end MullerSchupp.Action

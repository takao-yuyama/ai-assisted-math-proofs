import WNResidualOneEnded
import WNGrammarBoundaryObstruction
import WNSurfaceOrientationExclusion

/-! The terminal subgroup obstructions in the geometric argument.
Both geometric alternatives use ordinary group embeddings and boundary
topology and are independent of the formal-language predicate. -/
namespace WellNestedWordProblem.Classification
open WNPlane WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.RayBoundary
open MullerSchupp.CenterGeometry (Marking)
open scoped WellNestedWordProblem.SurfaceOrientation
attribute [local instance] WNPlane.projectInstance

inductive SurfaceOrUncut (G:Type) [Group G] : Prop
  | orientable (k:Nat) (genus:1≤k) (f:WellNestedWordProblem.SurfaceMCFG.Cayley.Vertex k→*G) (inj:Function.Injective f)
  | nonorientable (k:Nat) (genus:1≤k) (f:WellNestedWordProblem.SurfaceOrientation.Square k→*G) (inj:Function.Injective f)
  | uncut {H T:Type} [Group H] [Infinite H] {v:T→H} (f:H→*G) (inj:Function.Injective f)
      (m:Marking v) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C) (ends:OneEnded v)
      (loc:LocallyConnectedSpace (Boundary (wordDistance m) (1:H)))
      (points:∀U:Set (Boundary (wordDistance m) (1:H)),IsOpen U→IsConnected U→∀p∈U,IsPreconnected (U \ {p}))

theorem surface_or_uncut_obstructs {G:Type} [Group G] (witness:SurfaceOrUncut G) :
    ¬HasWellNestedWordProblem G := by
  cases witness with
  | nonorientable k pos e inj =>
    rintro ⟨_,_,⟨m⟩,gram⟩
    exact WellNestedWordProblem.SurfaceOrientation.no_square m gram k pos e inj
  | orientable k pos e inj =>
    rintro ⟨_,_,⟨m⟩,gram⟩
    by_cases one:k=1
    · subst k
      let t := WellNestedWordProblem.SurfaceOrientation.torusEmbedding
      exact no_plane m gram ⟨⟨e∘t.toFun,inj.comp t.injective,(congrArg e t.zero).trans e.map_one,
        fun x y=>(congrArg e (t.add x y)).trans (e.map_mul _ _)⟩⟩
    · exact WellNestedWordProblem.SurfaceSubgroup.no_embedding m gram k (by omega) ⟨e,e.map_one,e.map_mul⟩ inj
  | uncut f inj m C hyp ends loc points =>
    let _ := loc
    exact no_cut_subgroup_obstruction f inj m hyp ends points

/-- Explicit conditional end-to-end interface. Its two hypotheses are
geometric statements and do not mention the language class or virtual
freeness. They are not declarations of axioms. -/
theorem classification_of_geometric_inputs {G:Type} [Group G] [Group.FG G]
    (residual:∀{T:Type} {v:T→G} (m:Marking v), (∃C,Rips.FourPoint (wordDistance m) C) →
      CubicalWallData m → Group.ResiduallyFinite G)
    (subgroups:∀(J:Type) [Group J] [Group.FG J] [Infinite J] (f:J→*G),Function.Injective f →
      (∀x:J,IsOfFinOrder x→x=1) → ∀{T:Type} {v:T→J} (m:Marking v),
      OneEnded v → (∃C,Rips.FourPoint (wordDistance m) C) → SurfaceOrUncut J) :
    HasWellNestedWordProblem G ↔ ∃H:Subgroup G,H.FiniteIndex∧IsFreeGroup H := by
  refine ⟨fun wp=>?_,hasWellNestedWordProblem_of_exists_finiteIndex_and_isFreeGroup⟩
  classical
  by_contra bad
  obtain ⟨A,e,⟨mm⟩⟩ := fg_marking G
  let m := TreeAdjoiningLanguages.MonoidWordMarking.symmetrize mm
  obtain ⟨hyp,cubes⟩ := geometric_conclusions m ((hasWellNestedWordProblem_iff_isWellNestedMCFL (TreeAdjoiningLanguages.MonoidWordMarking.ofSymmetric m)).mp wp)
  let _ := residual m hyp cubes
  obtain ⟨J,grp,f,inj,fg,infJ,lang,tf,_,ends⟩ := residual_one_ended wp bad
  let _ := fg; let _ := infJ
  obtain ⟨B,b,⟨small⟩⟩ := fg_marking J
  let mk := TreeAdjoiningLanguages.MonoidWordMarking.symmetrize small
  have geom := (geometric_conclusions mk ((hasWellNestedWordProblem_iff_isWellNestedMCFL (TreeAdjoiningLanguages.MonoidWordMarking.ofSymmetric mk)).mp lang)).1
  exact surface_or_uncut_obstructs (subgroups J f inj tf mk (ends mk) geom) lang

end WellNestedWordProblem.Classification
#print axioms WellNestedWordProblem.Classification.surface_or_uncut_obstructs
#print axioms WellNestedWordProblem.Classification.classification_of_geometric_inputs

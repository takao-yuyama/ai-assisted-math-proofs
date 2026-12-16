import WellNestedWordProblem.CubicalGeometry.LongFillings
import WellNestedWordProblem.CubicalGeometry.WordProblemFamily

/-! The first peripherally finite filling for the cubulation supplied by
a well-nested word problem. If there are no infinite stabilizers the
original action already has finite stabilizer for every cube. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter
open WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.CubicalGeometry.Depth Classical
open MullerSchupp.GroupComparisons (GroupLaw)
attribute [local instance] Electric.Combing.toGroup
variable {G T : Type} [GroupLaw G] {ev : T → G}

def PointFamilies (m : MullerSchupp.CenterGeometry.Marking ev) : Prop :=
    ∃ C : Nat, Rips.FourPoint (wordDistance m) C ∧ ∃ seeds : List (Set G), ∃ L : LocalFamily seeds,
      ∀ r : L.cells, (∃ Q, IsQuasiconvex m (pointGroup r.val) Q) ∧ FreeSub (pointGroup r.val)

def DiscretePointFamilies (m : MullerSchupp.CenterGeometry.Marking ev) : Prop :=
    ∃ C : Nat, Rips.FourPoint (wordDistance m) C ∧ ∃ seeds : List (Set G), Discrete seeds ∧
    ∃ L : LocalFamily seeds, ∀ r : L.cells, (∃ Q, IsQuasiconvex m (pointGroup r.val) Q) ∧ FreeSub (pointGroup r.val)

def FillingAlternative (G : Type) [GroupLaw G] : Prop :=
    ∃ seeds : List (Set G), ∃ L : LocalFamily seeds,
    (∀ c : Finset (Orientation seeds), Good c → Finite (stabilizer c)) ∨
    ∃ F : Family (fun r : L.cells => pointGroup r.val),
      ∀ (K : ∀ r : L.cells, Subgroup (pointGroup r.val)), (∀ r, (K r).FiniteIndex) →
      ∀ bad : ∀ a : F.configs, Finset (setwise G a.val),
        (∀ a, 1 ∉ bad a) → Nonempty (Filling F K bad)

theorem prepare_local_families (m : MullerSchupp.CenterGeometry.Marking ev)
    (seeds : List (Set G)) (disc : Discrete seeds)
    (stabs : ∀ v : Orientation seeds, (dualGraph seeds).Reachable (principal seeds 1) v →
      (∃ Q, IsQuasiconvex m (orientationStabilizer v) Q) ∧ FreeSub (orientationStabilizer v))
    (reps : Finset (Finset (Orientation seeds))) (cover : ∀ c, Good c →
      ∃ x : G, c.image (translateChoice x) ∈ reps) : ∃L : LocalFamily seeds,
      ∀ r : L.cells, (∃ Q, IsQuasiconvex m (pointGroup r.val) Q) ∧ FreeSub (pointGroup r.val) := by
  obtain ⟨L⟩ := local_family disc ⟨reps,cover⟩ (fun v h => (stabs v h).2)
  refine ⟨L,?_⟩
  intro r
  have good := L.good r.val r.property
  refine ⟨point_convex m r.val (fun v hv => (stabs v (good.2 v hv)).1),?_⟩
  obtain ⟨v,hv,_,_,_,_⟩ := good.1
  let map := Subgroup.inclusion (point_le r.val)
  exact free_under_embedding map (Subgroup.inclusion_injective _) (stabilizer_free r.val v hv (stabs v (good.2 v hv)).2)

theorem prepare_families (m : MullerSchupp.CenterGeometry.Marking ev) (C : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (seeds : List (Set G)) (disc : Discrete seeds)
    (stabs : ∀ v : Orientation seeds, (dualGraph seeds).Reachable (principal seeds 1) v →
      (∃ Q, IsQuasiconvex m (orientationStabilizer v) Q) ∧ FreeSub (orientationStabilizer v))
    (reps : Finset (Finset (Orientation seeds))) (cover : ∀ c, Good c →
      ∃ x : G, c.image (translateChoice x) ∈ reps) : PointFamilies m :=
  ⟨C,hyp,seeds,prepare_local_families m seeds disc stabs reps cover⟩

theorem deepest_or_finite (m : MullerSchupp.CenterGeometry.Marking ev) (C : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    {seeds : List (Set G)} (L : LocalFamily seeds)
    (props : ∀r : L.cells, ∃Q,IsQuasiconvex m (pointGroup r.val) Q) :
    (∀ c : Finset (Orientation seeds), Good c → Finite (stabilizer c)) ∨
      Nonempty (Family (fun r : L.cells => pointGroup r.val)) := by
  by_cases finite : ∀ r : L.cells, Finite (pointGroup r.val)
  · left
    have finite_rep (r : L.cells) : Finite (stabilizer r.val) := by
      have _ := finite r
      let D := (pointGroup r.val).subgroupOf (stabilizer r.val)
      let embed (x : D) : pointGroup r.val := ⟨x.val.val,x.property⟩
      have tiny := Finite.of_injective embed (fun x y e => Subtype.ext (Subtype.ext
        (congrArg (fun a : pointGroup r.val => a.val) e)))
      exact (Subgroup.finite_iff_finite_and_finiteIndex D).mpr ⟨tiny,point_index r.val⟩
    intro c good
    obtain ⟨g,mem⟩ := L.cover c good
    let r : L.cells := ⟨_,mem⟩
    have _ := finite_rep r
    let into (a : stabilizer c) : stabilizer r.val := ⟨g*a.val*g⁻¹,translate_stabilizer g a.property⟩
    exact Finite.of_injective into (fun x y e => Subtype.ext ((MulAut.conj g).injective (congrArg (fun a : stabilizer r.val => a.val) e)))
  · push Not at finite
    obtain ⟨i,live⟩ := finite
    choose bound qc using props
    let Q := Finset.univ.sup bound
    have uniform (r : L.cells) : IsQuasiconvex m (pointGroup r.val) Q := by
      intro a h0 h1 j hj
      obtain ⟨x,hx,close⟩ := qc r a h0 h1 j hj
      exact ⟨x,hx,close.trans (Finset.le_sup (f := bound) (Finset.mem_univ r))⟩
    let H := fun r : L.cells => pointGroup r.val
    exact Or.inr (induced_family m C Q hyp H uniform i live)

theorem filling_of_point_families (m : MullerSchupp.CenterGeometry.Marking ev) (data_ : PointFamilies m) :
    FillingAlternative G := by
  obtain ⟨C,hyp,seeds,L,props⟩ := data_
  refine ⟨seeds,L,?_⟩
  rcases deepest_or_finite m C hyp L (fun r => (props r).1) with finite|nonempty
  · exact Or.inl finite
  · obtain ⟨F⟩ := nonempty
    let H := fun r : L.cells => pointGroup r.val
    refine Or.inr ⟨F,?_⟩
    intro K fi bad outside
    let _ := fi
    exact long_fillings m C hyp H (fun r => (props r).1) (fun r => (props r).2) F K bad outside

end WellNestedWordProblem.Geometry.Walls.CubicalCenter

namespace WellNestedWordProblem.Classification
open WellNestedMCFG WNPlane WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.Walls.CubicalCenter
open MullerSchupp.GrammarDifferences (read)
attribute [local instance] WNPlane.projectInstance
variable {G T : Type} [Group G] {ev : T → G}

theorem cube_discrete_point_families (m : MullerSchupp.CenterGeometry.Marking ev) (wp : IsWellNestedMCFL {w | read ev w = 1}) :
    DiscretePointFamilies m := by
  let mon := TreeAdjoiningLanguages.MonoidWordMarking.ofSymmetric m
  have finite := WellNestedWordProblem.Quotient.FixedGrid.finite_action mon wp
  obtain ⟨J,Z,frame,P,a,b,k,B,_,sound,big,law⟩ :=
    marked_presentation m wp finite (CommensuratorSpines.commensurator_fg mon wp finite)
  obtain ⟨_,_,C,hyp⟩ := OrdinaryHyperbolicity.marked_grammar_geometry m P sound big wp law
  obtain ⟨seeds,_,⟨Q,half⟩,disc,stabs⟩ := marked_grammar_stabilizers m P sound big wp law
  obtain ⟨reps,cover⟩ := finite_cube_orbits m C hyp disc Q half
  exact ⟨C,hyp,seeds,disc,prepare_local_families m seeds disc stabs reps (fun c h => cover c h.1 h.2)⟩

theorem cube_point_families (m : MullerSchupp.CenterGeometry.Marking ev) (wp : IsWellNestedMCFL {w | read ev w = 1}) :
    PointFamilies m := by
  obtain ⟨C,hyp,seeds,_,props⟩ := cube_discrete_point_families m wp
  exact ⟨C,hyp,seeds,props⟩

theorem cube_first_filling (m : MullerSchupp.CenterGeometry.Marking ev) (wp : IsWellNestedMCFL {w | read ev w = 1}) :
    FillingAlternative G := filling_of_point_families m (cube_point_families m wp)

#print axioms cube_first_filling
end WellNestedWordProblem.Classification

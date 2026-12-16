import WNPlaneGeometryPowers
import WNPlaneAxisPresentation
import WNPlaneAxisOrbits

/-! Actual peripheral data from a finite collection of pairwise
nonconjugate cyclic directions with finitely generated commensurators. -/
namespace WNPlane.Axes
open MullerSchupp.ParentCosets (InfiniteOrder E)
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.GrammarDifferences (read)
open WellNestedWordProblem.Geometry.Relative WellNestedWordProblem.Geometry.Itineraries
open ShortCoset (commensuratorSubgroup)
attribute [local instance] WNPlane.projectInstance
variable {G J T : Type} [Group G]

theorem vc_of_fg (tf : TorsionFiniteWP) {ev : T→G} (m : Marking ev)
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | read ev w=1}) (a : G) (live : InfiniteOrder a)
    (fg : (commensuratorSubgroup a).FG) : Group.IsVirtuallyCyclic (commensuratorSubgroup a) := by
  classical
  obtain ⟨Y,gen⟩ := fg
  let xs := Y.toList
  have model (x : G) : x∈commensuratorSubgroup a ↔ MullerSchupp.CheckedPathLanguages.Generated xs x := by
    rw [←gen]; simpa [xs] using closure_iff xs x
  apply WellNestedWordProblem.LocalGrowth.vc_of_cover _ xs model
  apply locally_vc_commensurator_of_torsion tf m wp a live
  intro x hx
  exact (model x).mpr (.letter hx)

theorem build (tf : TorsionFiniteWP) {ev : T→G} (m : Marking ev)
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | read ev w=1}) (a : J→G)
    (live : ∀j,InfiniteOrder (a j)) (distinct : Distinct a)
    (fg : ∀j,(commensuratorSubgroup (a j)).FG) (ordinary : List G) (symm : ∀g∈ordinary,g⁻¹∈ordinary)
    (tags : List J) (all : ∀j,j∈tags) :
    ∃(I : Type) (A : WellNestedWordProblem.Geometry.Relative.Axes G J I) (P : Presentation A),
      P.ordinary=ordinary ∧ P.tags=tags ∧ SoundReps A P ∧ WellNestedWordProblem.Geometry.Powers.BigPowers A.gen ∧
      ∀j x,Peripheral A j x↔E (a j) x := by
  classical
  obtain ⟨rho,alive,diff,rigid,_,stabs⟩ := normalize m wp a live distinct
  have vc (j : J) : Group.IsVirtuallyCyclic (commensuratorSubgroup (rho j)) := by
    have eq : commensuratorSubgroup (rho j)=commensuratorSubgroup (a j) := Subgroup.ext (stabs j)
    exact eq ▸ vc_of_fg tf m wp (a j) (live j) (fg j)
  obtain ⟨P,o,ts,sound⟩ := presentation rho diff rigid alive vc ordinary symm tags all
  refine ⟨Index rho,frame rho diff,P,o,ts,sound,?_,fun j x => (peripheral rho diff rigid j x).trans (stabs j x)⟩
  exact ShortCoset.geometry_big_powers_of_torsion tf m wp gen (infinite_gen rho alive)
    (fun _ _ ne h => ne (distinct_indices rho diff rigid h))

theorem build_family (tf : TorsionFiniteWP) {ev : T→G} (m : Marking ev)
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | read ev w=1}) [Finite J] (a : J→G)
    (live : ∀j,InfiniteOrder (a j)) (fg : ∀j,(commensuratorSubgroup (a j)).FG)
    (ordinary : List G) (symm : ∀g∈ordinary,g⁻¹∈ordinary) :
    ∃(I : Type) (A : WellNestedWordProblem.Geometry.Relative.Axes G (Orbits a) I) (P : Presentation A),
      P.ordinary=ordinary ∧ SoundReps A P ∧ WellNestedWordProblem.Geometry.Powers.BigPowers A.gen ∧
      (∀j x,Peripheral A j x↔E (representative a j) x) ∧
      ∀j:J,∃x:G,∀g:G,E (a j) g↔Peripheral A (Quotient.mk (orbitSetoid a) j) (push x g) := by
  classical
  let _ : Fintype (Orbits a) := Fintype.ofFinite _
  let tags := (Finset.univ : Finset (Orbits a)).toList
  obtain ⟨I,A,P,o,_,sound,big,equiv⟩ := build tf m wp (representative a) (fun i => live i.out)
    (representatives_distinct a) (fun i => fg i.out) ordinary symm tags (by intro; simp [tags])
  refine ⟨I,A,P,o,sound,big,equiv,fun j => ?_⟩
  obtain ⟨x,h⟩ := cover_orbits a j
  exact ⟨x,fun g => (MullerSchupp.ParentCosets.parent_child_commensurators h g).trans (equiv _ _).symm⟩

#print axioms build_family
end WNPlane.Axes

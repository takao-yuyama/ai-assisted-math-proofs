import WNPlaneMapDiscrepancy
import WNPlaneIndependentPowers

/-! A pair of maps with finitely generated, non-virtually-cyclic
images has an infinite-order witness in distinct directions precisely
when the equalizer has infinite index. -/
namespace WNPlane.MapDirections
open MullerSchupp.ParentCosets (Related InfiniteOrder conj E)
open MullerSchupp.CheckedPathLanguages
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.GrammarDifferences (read)
open WellNestedMCFG
attribute [local instance] WNPlane.projectInstance
variable {F G T : Type} [Group F] [Group G] [Group.FG F]

theorem infinite_value (tf : TorsionFiniteWP) {ev:T→G} (m : Marking ev)
    (wp : IsWellNestedMCFL {w | read ev w=1}) (f : F→*G) (large : ¬Group.IsVirtuallyCyclic f.range) :
    ∃v,¬IsOfFinOrder (f v) := by
  classical
  by_contra! all
  have tor : IsMulTorsion f.range := by
    rintro ⟨x,y,rfl⟩
    obtain ⟨n,pos,one⟩ := (all y).exists_pow_eq_one
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,pos,Subtype.ext one⟩
  let _ := torsion_subgroup tf m wp f.range tor
  exact large inferInstance

theorem moves_direction (tf : TorsionFiniteWP) {ev:T→G} (m : Marking ev)
    (wp : IsWellNestedMCFL {w | read ev w=1}) (f : F→*G) (large : ¬Group.IsVirtuallyCyclic f.range)
    (z : G) (inf : InfiniteOrder z) : ∃h,¬E z (f h) := by
  classical
  by_contra! all
  obtain ⟨Y,gen⟩ := (Group.fg_iff_subgroup_fg f.range).mp inferInstance
  let xs := Y.toList
  have model (x : G) : x∈f.range ↔ Generated xs x := by
    rw [←gen]; simpa [xs] using closure_iff xs x
  apply large (WellNestedWordProblem.LocalGrowth.vc_of_cover _ xs model ?_)
  apply locally_vc_commensurator_of_torsion tf m wp z inf
  intro g hg
  obtain ⟨h,rfl⟩ := (model g).mpr (.letter hg)
  exact all h

theorem compare (tf : TorsionFiniteWP) {ev:T→G} (m : Marking ev)
    (wp : IsWellNestedMCFL {w | read ev w=1}) (f g : F→*G)
    (nonf : ¬Group.IsVirtuallyCyclic f.range) (nong : ¬Group.IsVirtuallyCyclic g.range) :
    (f.eqLocus g).FiniteIndex ↔ Same f g := by
  classical
  refine ⟨same_of_index,fun same => ?_⟩
  let pair (b : Bool) := if b then g else f
  obtain ⟨v,both⟩ := ShortCoset.simultaneous_infinite tf m wp pair Finset.univ (by
    intro b _
    cases b with
    | false => exact infinite_value tf m wp f nonf
    | true => exact infinite_value tf m wp g nong)
  have fv : InfiniteOrder (f v) := (infinite_iff _).mpr (both false (by simp))
  have gv : InfiniteOrder (g v) := (infinite_iff _).mpr (both true (by simp))
  obtain ⟨t,moves⟩ := moves_direction tf m wp f nonf _ fv
  apply equalizer_of_witnesses tf m wp same v (t*v*t⁻¹) fv gv
  · rw [map_conj]; exact MullerSchupp.ParentCosets.infinite_conj _ fv
  · rw [map_conj]; exact MullerSchupp.ParentCosets.infinite_conj _ gv
  · rw [map_conj]; exact moves

theorem detect (tf : TorsionFiniteWP) {ev:T→G} (m : Marking ev)
    (wp : IsWellNestedMCFL {w | read ev w=1}) (f g : F→*G)
    (nonf : ¬Group.IsVirtuallyCyclic f.range) (nong : ¬Group.IsVirtuallyCyclic g.range)
    (inequivalent : ¬(f.eqLocus g).FiniteIndex) :
    ∃ v,InfiniteOrder (f v) ∧ InfiniteOrder (g v) ∧ ¬Related (f v) (g v) := by
  by_contra! none
  exact inequivalent ((compare tf m wp f g nonf nong).mpr (fun v fv gv => none v fv gv))

#print axioms compare
#print axioms detect
end WNPlane.MapDirections

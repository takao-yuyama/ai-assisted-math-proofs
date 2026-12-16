import WNPlaneBigPowers
import WNPlaneAxisNormalization

/-! A reduced equal-power word that stays in a single commensurator
has at most one letter and that letter lies in the specified direction. -/
namespace WNPlane.ShortCoset
open MullerSchupp.ParentCosets (Related InfiniteOrder)
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.GrammarDifferences (read)
open WellNestedMCFG WellNestedWordProblem.PowerRays
attribute [local instance] WNPlane.projectInstance
variable {G T : Type} [Group G]

private theorem first_fixed (tf : TorsionFiniteWP) {ev:T→G} (m : Marking ev)
    (wp : IsWellNestedMCFL {w | read ev w=1}) (z a : G) (iz : InfiniteOrder z) (w : List G)
    (red : separated (a::w)) (live : ∀g∈a::w,InfiniteOrder g)
    (all : ∀n:ℕ,pure (a::w) n∈commensuratorSubgroup z) : Related z a := by
  by_contra diff
  obtain ⟨S,gen,sf⟩ := Group.fg_iff.mp (fg_of_marking m)
  have lines : MullerSchupp.ParentCosets.LocalLines G := TreeAdjoiningLanguages.HeadVirtuallyCyclic.lines_of_local_vc (locally_vc_commensurator_of_torsion tf m wp)
  have growth (b:G) (h:InfiniteOrder b) := WellNestedWordProblem.LocalGrowth.commensurator_relative_of_torsion tf m wp sf h
  let M := (a::w).length+2
  have none := no_short_coset m wp sf gen (commensuratorSubgroup z) (growth z iz) z (fun c hc ic => lines iz hc ic)
    (no_equal_identity m wp sf gen lines growth M) a w (by dsimp [M]; omega) red live diff 0 1 (by decide) 1
  exact none (by simpa using all)

theorem one_factor (tf : TorsionFiniteWP) {ev:T→G} (m : Marking ev)
    (wp : IsWellNestedMCFL {w | read ev w=1}) (z : G) (inf : InfiniteOrder z) (w : List G)
    (red : separated w) (live : ∀g∈w,InfiniteOrder g)
    (all : ∀n:ℕ,pure w n∈commensuratorSubgroup z) :
    w=[] ∨ ∃g,w=[g] ∧ Related z g := by
  cases w with
  | nil => exact Or.inl rfl
  | cons a w =>
    have rel := first_fixed tf m wp z a inf w red live all
    cases w with
    | nil => exact Or.inr ⟨a,rfl,rel⟩
    | cons b w =>
      have amem : a∈commensuratorSubgroup z := (Axes.same_stabilizer rel a).mpr (MullerSchupp.ParentCosets.e_refl _)
      have tail (n:ℕ) : pure (b::w) n∈commensuratorSubgroup z := by
        have front := (commensuratorSubgroup z).pow_mem amem n
        have h := all n
        change MullerSchupp.ParentCosets.pow a n * pure (b::w) n∈commensuratorSubgroup z at h
        rw [natPow_project] at h
        simpa only [inv_mul_cancel_left] using (commensuratorSubgroup z).mul_mem ((commensuratorSubgroup z).inv_mem front) h
      have next_ := first_fixed tf m wp z b inf w red.2 (fun c hc => live c (by simp [hc])) tail
      exact False.elim (red.1 (MullerSchupp.ParentCosets.related_trans (MullerSchupp.ParentCosets.related_symm rel) next_))

#print axioms one_factor
end WNPlane.ShortCoset

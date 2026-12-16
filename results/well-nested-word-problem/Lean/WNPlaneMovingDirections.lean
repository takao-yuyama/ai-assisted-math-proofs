import WNPlaneDirectionTests
import WNPlaneBigPowers

/-! Independent infinite movers eventually separate two directions.
When a direction is already that of its mover, it stays fixed as a
direction and the argument can be applied from the opposite side. -/
namespace WNPlane.MapDirections
open MullerSchupp.ParentCosets (Related InfiniteOrder conj)
open WNPlane.ShortCoset
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.GrammarDifferences (read)
open WellNestedMCFG
attribute [local instance] WNPlane.projectInstance
variable {G T : Type} [Group G]

private theorem fixed_mover (u z : G) (r : Related z u) (n : ℕ) : Related (conj (u^n) z) u := by
  have h := MullerSchupp.ParentCosets.related_conj (u^n) r
  have same : conj (u^n) u=u := by
    rw [raw_conj,((Commute.refl u).pow_left n).eq,mul_inv_cancel_right]
  simpa only [same] using h

private theorem open_arc (tf : TorsionFiniteWP) {ev:T→G} (m : Marking ev)
    (wp : IsWellNestedMCFL {w | read ev w=1}) (z b u v : G) (iz : InfiniteOrder z)
    (iu : InfiniteOrder u) (iv : InfiniteOrder v) (apart : ¬Related u v) (from_u : ¬Related z u) :
    ∃K:ℕ,∀n>K,(Test.mk z b u v).good n := by
  obtain ⟨S,gen,fin⟩ := Group.fg_iff.mp (fg_of_marking m)
  have lines : MullerSchupp.ParentCosets.LocalLines G := TreeAdjoiningLanguages.HeadVirtuallyCyclic.lines_of_local_vc (locally_vc_commensurator_of_torsion tf m wp)
  have growth (a:G) (a_inf : InfiniteOrder a) := WellNestedWordProblem.LocalGrowth.commensurator_relative_of_torsion tf m wp fin a_inf
  have no : NoShortIdentity G 4 := no_equal_identity m wp fin gen lines growth 4
  have separate : WellNestedWordProblem.PowerRays.separated [u⁻¹,v] := ⟨fun e => apart (MullerSchupp.ParentCosets.related_trans
    (MullerSchupp.ParentCosets.related_symm (inverse_line _)) e),trivial⟩
  obtain ⟨K,h⟩ := separated_transport m wp fin gen z b u⁻¹ [v] (growth z iz) lines iz no (by simp) separate
    (by intro a ha; rcases List.mem_cons.mp ha with rfl|h; exact infinite_inverse iu; exact (List.mem_singleton.mp h) ▸ iv)
    (fun r => from_u (MullerSchupp.ParentCosets.related_trans r (inverse_line u)))
  refine ⟨K,fun n hn r => h n hn ?_⟩
  have e : pure [u⁻¹,v] n=(u^n)⁻¹*v^n := by simp [pure_product,inv_pow]
  simpa only [e] using (relative z b (u^n) (v^n)).mp r

theorem eventually_separate (tf : TorsionFiniteWP) {ev:T→G} (m : Marking ev)
    (wp : IsWellNestedMCFL {w | read ev w=1}) (z b u v : G) (iz : InfiniteOrder z) (ib : InfiniteOrder b)
    (iu : InfiniteOrder u) (iv : InfiniteOrder v) (apart : ¬Related u v) :
    ∃K:ℕ,∀n>K,(Test.mk z b u v).good n := by
  by_cases zsame : Related z u
  · by_cases bsame : Related b v
    · exact ⟨0,fun n _ r => apart (MullerSchupp.ParentCosets.related_trans (MullerSchupp.ParentCosets.related_symm (fixed_mover _ _ zsame n))
        (MullerSchupp.ParentCosets.related_trans r (fixed_mover _ _ bsame n)))⟩
    · obtain ⟨K,h⟩ := open_arc tf m wp b z v u ib iv iu (fun e => apart (MullerSchupp.ParentCosets.related_symm e)) bsame
      exact ⟨K,fun n hn r => h n hn (MullerSchupp.ParentCosets.related_symm r)⟩
  · exact open_arc tf m wp z b u v iz iu iv apart zsame

theorem eventually_avoid (tf : TorsionFiniteWP) {ev:T→G} (m : Marking ev)
    (wp : IsWellNestedMCFL {w | read ev w=1}) (z b u : G) (ib : InfiniteOrder b)
    (iu : InfiniteOrder u) (apart : ¬Related b u) :
    ∃K:ℕ,∀n>K,¬Related (conj (u^n) z) b := by
  obtain ⟨S,gen,fin⟩ := Group.fg_iff.mp (fg_of_marking m)
  have lines : MullerSchupp.ParentCosets.LocalLines G := TreeAdjoiningLanguages.HeadVirtuallyCyclic.lines_of_local_vc (locally_vc_commensurator_of_torsion tf m wp)
  have growth (a:G) (a_inf : InfiniteOrder a) := WellNestedWordProblem.LocalGrowth.commensurator_relative_of_torsion tf m wp fin a_inf
  have no : NoShortIdentity G 3 := no_equal_identity m wp fin gen lines growth 3
  obtain ⟨K,h⟩ := separated_transport m wp fin gen b z u [] (growth b ib) lines ib no (by simp) trivial
    (fun a ha => (List.mem_singleton.mp ha) ▸ iu) apart
  exact ⟨K,fun n hn r => h n hn (by simpa [pure_product] using MullerSchupp.ParentCosets.related_symm r)⟩

#print axioms eventually_separate
end WNPlane.MapDirections

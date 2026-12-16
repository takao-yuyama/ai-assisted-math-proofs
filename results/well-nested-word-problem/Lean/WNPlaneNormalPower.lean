import WNPlanePowerCoding
import WNPlaneCommensurator

/-! A single power of an infinite cyclic direction is normalized by its
entire commensurator. Both signs and all conjugators use the same exponent. -/
namespace WNPlane
open WellNestedMCFG
open MullerSchupp.GroupComparisons (GroupLaw)
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.GrammarDifferences (read)
open MullerSchupp.ParentCosets (pow conj UpToInv InfiniteOrder commensurator)
open MullerSchupp.CenterCommensurator (Signed)

section
attribute [local instance] projectInstance

theorem normal_power_mathlib {G T : Type} [Group G] {ev : T→G} (m : Marking ev)
    (wn : IsWellNestedMCFL {w | read ev w=1}) (a : G) (ord : InfiniteOrder a) :
    ∃ M : ℕ, 0<M ∧ ∀g, (commensurator a).mem g → Signed (pow a M) g := by
  have inf : ¬IsOfFinOrder a := by
    intro tors
    obtain ⟨n,hn,one⟩ := tors.exists_pow_eq_one
    exact ord n hn ((natPow_project a n).trans one)
  obtain ⟨R,hr,pos⟩ := PowerCoding.uniform_conjugate_power m wn a a inf
  obtain ⟨S,hs,neg⟩ := PowerCoding.uniform_conjugate_power m wn a a⁻¹ inf
  refine ⟨R*S,Nat.mul_pos hr hs,?_⟩
  intro g hg
  obtain ⟨p,q,hp,_,sign⟩ := hg
  obtain rfl := balanced m wn a ord sign
  rw [←MullerSchupp.ParentCosets.conj_pow,natPow_project] at sign
  rcases sign with keep|flip
  · have fixed := pos g ⟨p,hp,keep⟩
    have e : Signed (pow a R) g := Or.inl (by rw [natPow_project]; exact fixed.symm)
    simpa [MullerSchupp.ParentCosets.pow_mul] using MullerSchupp.CenterCommensurator.sign_of_power e S
  · have e : a^p=MulAut.conj g ((a⁻¹)^p) := by
      rw [inv_pow,map_inv]
      exact flip
    have fixed := neg g ⟨p,hp,e⟩
    rw [inv_pow,map_inv] at fixed
    have sg : Signed (pow a S) g := Or.inr (by
      rw [natPow_project]
      exact inv_inj.mp (by simpa using fixed.symm : (MulAut.conj g (a^S))⁻¹=(a^S)⁻¹⁻¹))
    simpa [MullerSchupp.ParentCosets.pow_mul,Nat.mul_comm S R] using MullerSchupp.CenterCommensurator.sign_of_power sg R
end

theorem normal_power {G T : Type} [GroupLaw G] {ev : T→G} (m : Marking ev)
    (wn : IsWellNestedMCFL {w | read ev w=GroupLaw.one}) (a : G) (ord : InfiniteOrder a) :
    ∃ M : ℕ, 0<M ∧ ∀g, (commensurator a).mem g → Signed (pow a M) g := by
  let _ := mathGroup G
  exact normal_power_mathlib m wn a ord

#print axioms normal_power
end WNPlane

import WNPlaneEvaluationSelection
import WNPlaneDirectionalFactor

/-! Joint faithfulness and single-factor detection for the actual
universal evaluation homomorphisms from the formal free product. -/
namespace WNPlane.EvaluationProduct
open MullerSchupp.ParentCosets (Related InfiniteOrder)
open Monoid.CoprodI ShortCoset
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.GrammarDifferences (read)
open WellNestedMCFG
attribute [local instance] WNPlane.projectInstance
variable {F G I J T : Type} [Group F] [Group G] [Group.FG F]

structure Data (F G I J : Type) [Group F] [Group G] where
  maps : I→F→*G
  map_large : ∀i,¬Group.IsVirtuallyCyclic (maps i).range
  distinct : ∀i j,i≠j→¬((maps i).eqLocus (maps j)).FiniteIndex
  axes : J→G
  live : ∀j,InfiniteOrder (axes j)
  different : ∀i j,i≠j→¬Related (axes i) (axes j)

omit [Group.FG F] in
theorem sep {f : I→F→*G} {a : J→G} {w : Word (Factor F (I:=I) (J:=J))}
    {xs : List G} {h:F} (good : Chosen f a w.toList xs h) : WellNestedWordProblem.PowerRays.separated (w.toList.map (atPoint f a h)) := by
  apply (sep_chain _).mpr
  apply (List.isChain_map _).mpr
  rw [List.isChain_iff_forall_rel_of_append_cons_cons]
  intro s t u v eq r
  have hs : s∈w.toList := eq ▸ (by simp)
  have ht : t∈w.toList := eq ▸ (by simp)
  exact good.apart s hs t ht ((List.isChain_iff_forall_rel_of_append_cons_cons.mp w.chain_ne) eq)
    (MullerSchupp.ParentCosets.related_trans (MullerSchupp.ParentCosets.related_symm (good.direction s hs)) (MullerSchupp.ParentCosets.related_trans r (good.direction t ht)))

theorem jointly_faithful (tf : TorsionFiniteWP) {ev : T→G} (m : Marking ev) (wp : IsWellNestedMCFL {w | read ev w=1})
    (D : Data F G I J) (v : Product F I J) (unit : ∀x:F,evaluate D.maps D.axes x v=1) : v=1 := by
  classical
  let w := Word.equiv v
  have repr : w.prod=v := Word.equiv.symm_apply_apply v
  obtain ⟨x,good⟩ := choose_support tf m wp D.maps D.map_large D.distinct D.axes D.live D.different w.toList w.ne_one [] (by simp)
  let l := w.toList.map (atPoint D.maps D.axes x)
  have all (n:ℕ) : pure l n=1 := (evaluation_power _ _ _ _ _).symm.trans (repr ▸ unit (x^n))
  have non : l=[] := by
    by_contra ne
    obtain ⟨S,gen,sf⟩ := Group.fg_iff.mp (fg_of_marking m)
    have lines : MullerSchupp.ParentCosets.LocalLines G := TreeAdjoiningLanguages.HeadVirtuallyCyclic.lines_of_local_vc (locally_vc_commensurator_of_torsion tf m wp)
    apply no_equal_identity m wp sf gen lines (fun z hz => WellNestedWordProblem.LocalGrowth.commensurator_relative_of_torsion tf m wp sf hz)
      (l.length+1) l (List.length_pos_iff.mpr ne) (by omega) (sep good) _ all
    intro g hg; obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hg; exact good.live _ hs
  have empty := List.map_eq_nil_iff.mp non
  rw [←repr]; simp [Word.prod,empty]

theorem detects_factor (tf : TorsionFiniteWP) {ev : T→G} (m : Marking ev) (wp : IsWellNestedMCFL {w | read ev w=1})
    (D : Data F G I J) (z : G) (inf : InfiniteOrder z) (v : Product F I J)
    (inside : ∀x:F,evaluate D.maps D.axes x v∈commensuratorSubgroup z) :
    v=1 ∨ ∃j:J,Related z (D.axes j) ∧ ∃q:Character F,v=Monoid.CoprodI.of (i:=(.inr j : I⊕J)) (M:=Factor F) q := by
  classical
  let w := Word.equiv v
  have repr : w.prod=v := Word.equiv.symm_apply_apply v
  obtain ⟨x,good⟩ := choose_support tf m wp D.maps D.map_large D.distinct D.axes D.live D.different w.toList w.ne_one [z]
    (by intro t ht; exact (List.mem_singleton.mp ht) ▸ inf)
  let l := w.toList.map (atPoint D.maps D.axes x)
  have all (n:ℕ) : pure l n∈commensuratorSubgroup z := by
    rw [←evaluation_power,repr]; exact inside (x^n)
  have live (t:G) (ht:t∈l) : InfiniteOrder t := by
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht; exact good.live _ hs
  rcases one_factor tf m wp z inf l (sep good) live all with empty|⟨g,one,rz⟩
  · left; rw [←repr]; simp [Word.prod,List.map_eq_nil_iff.mp empty]
  · obtain ⟨s,hs,eqs⟩ := List.map_eq_singleton_iff.mp one
    have mem : s∈w.toList := by simp [hs]
    have related : Related z (base D.maps D.axes x s.1) := MullerSchupp.ParentCosets.related_trans (eqs ▸ rz) (good.direction s mem)
    obtain ⟨i,p⟩ := s
    cases i with
    | inl i =>
      exact False.elim (good.outside_ _ mem i rfl _ (by simp) (MullerSchupp.ParentCosets.related_symm related))
    | inr j =>
      refine Or.inr ⟨j,related,p,?_⟩
      rw [←repr]; simp [Word.prod,hs]

#print axioms jointly_faithful
#print axioms detects_factor
end WNPlane.EvaluationProduct

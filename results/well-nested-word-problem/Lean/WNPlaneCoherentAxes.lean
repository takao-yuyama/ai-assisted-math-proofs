import WNPlaneAxisOrbits
import WNPlaneAxisNormalization

/-! Choose one infinite cyclic subgroup in every direction of the
ambient group, coherently under all conjugations. No finite generation
of the commensurators is needed. -/
namespace WNPlane.Axes
open MullerSchupp.ParentCosets (InfiniteOrder Related)
open MullerSchupp.GrammarDifferences (read)
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open WellNestedMCFG
attribute [local instance] WNPlane.projectInstance
variable {G T : Type} [Group G]

structure System (G:Type) [Group G] where
  Dir : Type
  axis : Dir→G
  live : ∀d,InfiniteOrder (axis d)
  unique : ∀i j,Related (axis i) (axis j)→i=j
  cover : ∀a,InfiniteOrder a→∃d,Related a (axis d)
  transport : ∀c d,∃e,push c (axis d)=axis e ∨ push c (axis d)=(axis e)⁻¹

theorem coherent {ev:T→G} (m:Marking ev) (wp:IsWellNestedMCFL {w | read ev w=1}) : Nonempty (System G) := by
  classical
  let L := {g:G // InfiniteOrder g}
  let a : L→G := Subtype.val
  let rep := representative a
  have repLive (j : Orbits a) : InfiniteOrder (rep j) := j.out.property
  obtain ⟨rho,live,diff,rigid,rel,_⟩ := normalize m wp rep repLive (representatives_distinct a)
  refine ⟨⟨Index rho,gen,infinite_gen rho live,fun _ _ => distinct_indices rho diff rigid,?_,?_⟩⟩
  · intro t ht
    let q : L := ⟨t,ht⟩
    let j := Quotient.mk (orbitSetoid a) q
    obtain ⟨x,hx⟩ := cover_orbits a q
    have rx : Related (push x t) (rho j) := MullerSchupp.ParentCosets.related_trans hx (MullerSchupp.ParentCosets.related_symm (rel j))
    have ri := push_related x⁻¹ rx
    rw [push_push,inv_mul_cancel,push_one] at ri
    let d := point rho j x⁻¹
    have e : pair (gen d)=pair (push x⁻¹ (rho j)) := chosen d
    exact ⟨d,MullerSchupp.ParentCosets.related_trans ri (MullerSchupp.ParentCosets.related_symm (sign_related ((pair_iff _ _).mp e)))⟩
  · intro c d
    let e := point rho (origin d).1 (c*(origin d).2)
    refine ⟨e,(pair_iff _ _).mp ?_⟩
    rw [chosen e]
    change pair (push c (push _ _))=pair (push _ _)
    rw [push_push]

#print axioms coherent
end WNPlane.Axes

import Mathlib.GroupTheory.ResiduallyFinite
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Tactic.Group

/-! In a residually finite group the centralizer of a fixed element
can be retained inside a single finite-index subgroup avoiding any
specified finite set outside it. -/
namespace WellNestedWordProblem.Geometry.CentralizerSeparation
variable {G:Type} [Group G] [Group.ResiduallyFinite G]

theorem avoid (h:G) (ds:List G) (outside:∀d∈ds,¬Commute d h) :
    ∃K:Subgroup G,K.FiniteIndex ∧ (∀s:G,Commute s h → s∈K) ∧ ∀d∈ds,d∉K := by
  classical
  induction ds with
  | nil => exact ⟨⊤,inferInstance,by simp,by simp⟩
  | cons d ds ih =>
    obtain ⟨L,finite,keep,drop⟩:=ih (fun s hs=>outside s (List.mem_cons_of_mem _ hs))
    let c:=d*h*d⁻¹*h⁻¹
    have ne:c≠1 := by
      intro eq; apply outside d (by simp); change d*h=h*d
      calc d*h = c*(h*d) := by dsimp [c]; group
           _ = _ := by rw [eq,one_mul]
    obtain ⟨N,nN⟩:=Group.exists_finiteIndexNormalSubgroup_notMem c ne
    let π:=QuotientGroup.mk' N.toSubgroup
    let _ : Finite (G ⧸ N.toSubgroup) := Subgroup.finite_quotient_of_finiteIndex
    let H:Subgroup G := (Subgroup.centralizer {π h}).comap π
    have mem (g:G) : g∈H ↔ Commute (π g) (π h) := by
      change π g∈Subgroup.centralizer {π h} ↔ Commute _ _
      rw [Subgroup.mem_centralizer_singleton_iff]; exact Iff.rfl
    have dH:d∉H := by
      intro hit; apply nN
      apply (QuotientGroup.eq_one_iff c).mp
      change π c=1
      have two := ((mem d).mp hit).eq
      simp only [c,map_mul,map_inv,two]; group
    refine ⟨H⊓L,inferInstance,fun s cs=>⟨(mem s).mpr (by change π s*π h=π h*π s; simpa only [map_mul] using congrArg π cs.eq),keep s cs⟩,?_⟩
    intro s hs take
    rcases List.mem_cons.mp hs with eq|rest
    · exact dH (eq ▸ take.1)
    · exact drop _ rest take.2

#print axioms avoid
end WellNestedWordProblem.Geometry.CentralizerSeparation

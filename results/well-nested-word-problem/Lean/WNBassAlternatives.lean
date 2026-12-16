import WNBassProduct
import WNBassPartition

namespace WellNestedWordProblem.BassSerre
open MullerSchupp.GroupTree WellNestedWordProblem.ResidualFreeFactors
open WNPlane.FreeFactors (Fix)
attribute [local instance] WNPlane.projectInstance
variable {G V:Type} [Group G] {t:Rooted V} {a:Action G V t}

/-- A nontrivial action of a freely indecomposable group with trivial
edge stabilizers is an infinite cyclic action. -/
theorem cyclic (no:NoInversion a) (free:EdgeFree a) (indecomp:Indecomposable G) (moves:∀v,¬∀g,a.act g v=v) :
    Nonempty (Multiplicative ℤ≃*G) := by
  classical
  let d := connectedDomain a
  let e := decomposition d no free
  have trivial (q:Orbit a) : Subsingleton (Fix a (d.point q)) := by
    by_contra! nontriv
    let _ : Nontrivial (Factor d (.inl q)) := nontriv
    have full := Partition.factor_surjective (Factor d) e indecomp (.inl q)
    apply moves (d.point q)
    intro g
    obtain ⟨x,h⟩ := full g
    have eval : (x:G)=g := (evaluates_vertex d q x).symm.trans h
    exact eval ▸ x.property
  have extra : Nonempty (Extra d) := by
    by_contra! missing
    have all := generates d (⊥:Subgroup G) (fun q x=>by
      have eq : x=1 := (trivial q).elim _ _
      exact (eq ▸ Subgroup.one_mem _)) (fun q outside=>False.elim (missing.false ⟨q,outside⟩))
    apply moves t.root
    intro g
    have one : g=1 := show g∈(⊥:Subgroup G) from all ▸ Subgroup.mem_top _
    rw [one,act_one]
  let u := extra.some
  let p := (e.toMonoidHom.comp (Monoid.CoprodI.of (M:=Factor d) (i:=.inr u)))
  have onto := Partition.factor_surjective (Factor d) e indecomp (.inr u)
  exact ⟨MulEquiv.ofBijective p ⟨fun x y same=>(Monoid.CoprodI.of_injective (M:=Factor d) (Sum.inr u)) (e.injective same),onto⟩⟩

theorem split_or_cyclic (no:NoInversion a) (free:EdgeFree a) (moves:∀v,¬∀g,a.act g v=v) :
    (∃d:Factorization G,1<Fintype.card d.I) ∨ Nonempty (Multiplicative ℤ≃*G) := by
  by_cases h:Indecomposable G
  · exact Or.inr (cyclic no free h moves)
  · exact Or.inl (by simpa [Indecomposable] using h)

#print axioms split_or_cyclic
end WellNestedWordProblem.BassSerre

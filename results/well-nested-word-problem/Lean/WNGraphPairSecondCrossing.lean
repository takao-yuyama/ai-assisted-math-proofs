import WNGraphPairFiniteCrossingEdges
namespace WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut
open Function WellNestedWordProblem.GraphPair.Whitehead.TreeRay
variable {I E B:Type} [Fintype I] [DecidableEq E] [Fintype E] [Nontrivial E] [Finite B] [DecidableEq B]

/-- A cyclic incident at an irreducible free vertex cannot be the
only line cut by an ambient free-basis partition. The second line is
outside every indexed position of the first one. -/
theorem second_crossing (w:Multiword I E) (min:Minimal w) (ns:¬HasFreeSplitting w)
    (f:FreeGroup E→*FreeGroup B) (inj:Injective f) (g:FreeGroup B) (b:B→Bool) (t₀:Tag w)
    (hit:¬EqualEnds b g (f (elevationWord w t₀))):
    ∃x t,¬onBaseLine _ _ (immersed_multicycle min) t₀ x t ∧
      ¬EqualEnds b (g*f x) (f (elevationWord w t)):=by
  by_contra! none
  let imm:=immersed_multicycle min
  let c (x:FreeGroup E):=firstSide b (g*f x)
  obtain ⟨N,bound⟩:=pulls_back b f inj g
  have all:=no_isolated_crossing w min ns t₀ c N bound (by
    intro x t neg
    obtain ⟨M,keep⟩:=none x t neg
    exact ⟨M,fun j hj=>by simpa [c,mul_assoc] using keep j hj⟩)
  let p:=positive _ _ imm t₀
  let m:=negative _ _ imm t₀
  let l:=LoopCover.period (cyclicNext w) t₀
  have pos:0<l:=permutation_period_pos _ _
  have read:vertex p l=elevationWord w t₀:=pos_shift ..
  apply hit
  refine ⟨N,?_⟩
  intro j hj
  have far:N≤j*l:=hj.trans (Nat.le_mul_of_pos_right _ pos)
  have keeps:=eventual_color c N bound
  have eq:c (vertex p (j*l))=c (vertex m (j*l)):=((keeps.1 p _ far).trans (all p m)).trans (keeps.1 m _ far).symm
  obtain ⟨pw,mw⟩:=periodic_powers _ _ imm t₀ l iterate_minimalPeriod j
  rw [show vertex p (j*l)=vertex p l^j from pw,show vertex m (j*l)=(vertex p l)⁻¹^j from mw,read] at eq
  simpa only [c,map_pow,map_inv] using eq

#print axioms second_crossing
end WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut

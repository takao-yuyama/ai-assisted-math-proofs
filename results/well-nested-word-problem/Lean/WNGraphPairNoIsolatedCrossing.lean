import WNGraphPairOneExceptionalLine
namespace WellNestedWordProblem.GraphPair.Whitehead
open WellNestedWordProblem.GraphPair.Whitehead.TreeRay Function
variable {I E:Type} [Fintype I] [DecidableEq E] [Nontrivial E]

/-- For an irreducible pair, a clopen cut of its Cayley tree cannot
cross just one indexed peripheral line. The basepoint is any vertex on
the proposed exceptional line. The input is written in terms of actual
powers of the cyclic words in the free group. -/
theorem no_isolated_crossing (w:Multiword I E) (min:Minimal w) (ns:¬HasFreeSplitting w)
    (t₀:Tag w) (b:FreeGroup E→Bool) (N:ℕ)
    (stable:∀x,N≤FreeGroup.norm x → ∀d,b (x*letter d)=b x)
    (others:∀x t,¬onBaseLine _ _ (immersed_multicycle min) t₀ x t →
      ∃M,∀j:ℕ,M≤j → b (x*elevationWord w t^j)=b (x*(elevationWord w t)⁻¹^j)):
    ∀r s:TreeRay E,b (vertex r N)=b (vertex s N):=by
  have unsplit:¬SplitsBasis w:=fun h=>ns (free_splitting (Represents.refl w) h)
  have connected_:=connected min (support_of_nonsplit unsplit) unsplit
  have uncut:=uncut_all (no_cut_vertex min connected_)
  let L (_:TreeRay E) (n:ℕ) (x y:Direction E):Prop:=
    ∃t:Tag w,(n=0 → t≠t₀) ∧ (beforeAt w t,cyclicDir w t)=(x,y)
  have root (r:TreeRay E) (c:Direction E→Bool) (hit:∀d e,L r 0 d e → c d=c e):∀d e,c d=c e:=
    connected_without_one uncut t₀ c (fun t ne=>hit _ _ ⟨t,fun _=>ne,rfl⟩)
  have inner (r:TreeRay E) (n:ℕ):Splice.Uncut (L r (n+1)):=by
    intro q c hit
    apply uncut q c
    rintro x y xq yq ⟨t,eq⟩
    exact hit x y xq yq ⟨t,by omega,eq⟩
  apply constant_of_turns (fun r=>b (vertex r N)) L ⟨N,(eventual_color b N stable).2⟩
    (connected_forward L root inner)
  rintro r n d e hd he ⟨t,rootNe,edge⟩
  obtain ⟨left,right⟩:=Prod.mk.inj edge
  subst d;subst e
  let imm:=immersed_multicycle min
  have separate:¬onBaseLine _ _ imm t₀ (vertex r n) t:=by
    intro onAxis
    cases n with
    | zero=>exact rootNe rfl (origin_tag _ _ imm t₀ t r onAxis)
    | succ k=>exact behind _ _ imm t₀ t r k onAxis hd he
  let len:=LoopCover.period (cyclicNext w) t
  have read:vertex (positive _ _ imm t) len=elevationWord w t:=pos_shift ..
  exact TreeRay.axis_colors _ _ imm b N stable r n t len (permutation_period_pos _ _) iterate_minimalPeriod hd he
    _ read 1 (by decide) (by simpa only [one_mul] using others (vertex r n) t separate)

#print axioms no_isolated_crossing
end WellNestedWordProblem.GraphPair.Whitehead

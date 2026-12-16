import WNGraphPairDeletedTags
import WNGraphPairActualAxisColors
import WNGraphPairLiftedPeripheralEnds
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! The local turn-deletion argument for a clean cover of a rigid
free-group pair. At each sheet only one prescribed occurrence may be
omitted. Every other elevated peripheral loop cannot be carried by
a two-sided basis partition of the cover group. -/
namespace WellNestedWordProblem.GraphPair.Whitehead
open WellNestedWordProblem.GraphPair.Whitehead.TreeRay Function
variable {I E B Q:Type} [Fintype I] [DecidableEq E] [Fintype E] [Nontrivial E]
variable [DecidableEq B] [Finite B] [Group Q] [Finite Q]

omit [DecidableEq E] [Fintype E] [Nontrivial E] in
theorem immersed_multicycle {w:Multiword I E} (min:Minimal w):
    LoopCover.Immersed (cyclicNext w) (cyclicDir w):=by
  intro t
  let z:Turn E:=(opposite (cyclicDir w t),cyclicDir w (cyclicNext w t))
  obtain ⟨i,hit⟩:=(turn_positions w z).mpr ⟨t,rfl⟩
  exact immersed min i z hit

theorem permutation_period_pos {T:Type} [Finite T] (s:Equiv.Perm T) (t:T):0<LoopCover.period s t:=by
  have h:IsPeriodicPt s (orderOf s) t:=by
    change s^[orderOf s] t=t
    rw [s.iterate_eq_pow,pow_orderOf_eq_one]; rfl
  exact h.minimalPeriod_pos (orderOf_pos s)

noncomputable def elevationWord (w:Multiword I E) (t:Tag w):FreeGroup E:=
  LoopCover.loop (cyclicNext w) (cyclicDir w) FreeGroup.of t

/-- The survivors of a clean deletion at the vertices of the cover.
A nonzero positive power is sufficient; the word at the vertex is the
actual cyclic word starting at that occurrence. -/
def SurvivorCarrying (w:Multiword I E) (π:FreeGroup E→*Q)
    (f:π.ker≃*FreeGroup B) (b:B→Bool) (skip:Q→Tag w):Prop:=
  ∀(x:FreeGroup E)(t:Tag w),t≠skip (π x) →
    ∃(p:ℕ),0<p ∧ ∃z:π.ker,z.val=x*(elevationWord w t)^p*x⁻¹ ∧ z≠1 ∧
      ∃(k:FreeGroup B)(v:Bool),k⁻¹*f z*k∈sideSubgroup b v

theorem survivor_obstruction {w:Multiword I E} (minimal:Minimal w) (unsplit:¬HasFreeSplitting w)
    (na:¬RelativeAmalgam w) (nh:¬RelativeHNN w) (np:¬PantsRows w) (π:FreeGroup E→*Q)
    (r:Q→FreeGroup E) (rl:∀q,π (r q)=q) (r1:r 1=1)
    (f:π.ker≃*FreeGroup B) (b:B→Bool) (skip:Q→Tag w) (surv:SurvivorCarrying w π f b skip):
    ∀i j:B,b i=b j:=by
  let paint:=CoverCut.color π r rl f b
  obtain ⟨N,stable⟩:=CoverCut.bounded π r rl f b
  let colour (s:TreeRay E):=paint (vertex s N)
  have bound:=eventual_color paint N stable
  let L (s:TreeRay E) (n:ℕ):=survivingTurns w (skip (π (vertex s n)))
  have link (s:TreeRay E) (n:ℕ):Splice.Uncut (L s n):=uncut_surviving minimal unsplit na nh np _
  have imm:=immersed_multicycle minimal
  have constant:=constant_of_turns colour L ⟨N,bound.2⟩
    (connected_forward L (fun s=>connected_of_uncut (link s 0)) (fun s n=>link s (n+1))) (by
      intro s n d e hd he ls
      obtain ⟨t,ok,turn⟩:=ls
      obtain ⟨p,pos,z,eq,ne,carried⟩:=surv (vertex s n) t ok
      have ends:=CoverCut.elevation_ends π r rl f b (vertex s n) (elevationWord w t) p z eq ne carried
      let l:=LoopCover.period (cyclicNext w) t
      have read:vertex (positive _ _ imm t) l=elevationWord w t:=pos_shift _ _ imm t l
      obtain ⟨ld,le⟩:=Prod.mk.inj turn
      subst d; subst e
      exact TreeRay.axis_colors _ _ imm paint N stable s n t l (permutation_period_pos _ _) (iterate_minimalPeriod ..)
        hd he _ read p pos ends)
  intro i j
  obtain ⟨u,hu⟩:=CoverCut.both π r rl r1 f b N stable i
  obtain ⟨v,hv⟩:=CoverCut.both π r rl r1 f b N stable j
  exact hu.symm.trans ((constant u v).trans hv)

#print axioms survivor_obstruction
end WellNestedWordProblem.GraphPair.Whitehead

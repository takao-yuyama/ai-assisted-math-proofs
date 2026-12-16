import WNGraphPairDistinctEnds
import WNGraphPairPeripheralEnds

/-! A free splitting of a finite normal cover gives a nonconstant
finite-prefix colouring on the rays of the original marked tree.
The first-factor colour is evaluated after the actual Schreier
projection to the kernel. -/
namespace WellNestedWordProblem.GraphPair.Whitehead.CoverCut
open WellNestedWordProblem.GraphPair.Whitehead.TreeRay
variable {E B Q:Type} [DecidableEq E] [DecidableEq B] [Group Q]
variable (π:FreeGroup E→*Q) (r:Q→FreeGroup E) (lift:∀q,π (r q)=q)

def part (g:FreeGroup E):π.ker:=⟨g*(r (π g))⁻¹,by change π (g*(r (π g))⁻¹)=1; simp [lift]⟩

def jump (q:Q) (d:Direction E):π.ker:=
  ⟨r q*letter d*(r (q*π (letter d)))⁻¹,by change π _=1; simp [lift]⟩

theorem part_step (g:FreeGroup E) (d:Direction E):
    part π r lift (g*letter d)=part π r lift g*jump π r lift (π g) d:=by
  apply Subtype.ext
  change g*letter d*(r (π (g*letter d)))⁻¹ =
    (g*(r (π g))⁻¹)*(r (π g)*letter d*(r (π g*π (letter d)))⁻¹)
  rw [map_mul]; group

def color (f:π.ker≃*FreeGroup B) (b:B→Bool) (g:FreeGroup E):Bool:=firstSide b (f (part π r lift g))

theorem bounded [Finite Q] [Finite E] [Finite B] (f:π.ker≃*FreeGroup B) (b:B→Bool):
    ∃N,∀g,N≤FreeGroup.norm g → ∀d,color π r lift f b (g*letter d)=color π r lift f b g:=by
  classical
  let _ : Fintype Q:=Fintype.ofFinite _
  let _ : Fintype E:=Fintype.ofFinite _
  let J:=Finset.univ.sup (fun p:Q×Direction E=>FreeGroup.norm (f (jump π r lift p.1 p.2)))
  let S:=Finset.univ.sup (fun q:Q=>FreeGroup.norm (r q))
  let ι:=π.ker.subtype.comp f.symm.toMonoidHom
  obtain ⟨K,_,lip⟩:=lipschitz ι
  refine ⟨K*J+S+1,?_⟩
  intro g large d
  let h:=part π r lift g
  have hlen:FreeGroup.norm h.val≤K*FreeGroup.norm (f h):=by simpa [ι] using lip (f h)
  have dec:g=h.val*r (π g):=by simp [h,part]
  have glen:FreeGroup.norm g≤FreeGroup.norm h.val+FreeGroup.norm (r (π g)):=by
    calc FreeGroup.norm g=FreeGroup.norm (h.val*r (π g)):=congrArg FreeGroup.norm dec
         _ ≤ _ :=FreeGroup.norm_mul_le ..
  have sr:FreeGroup.norm (r (π g))≤S:=Finset.le_sup (f:=fun q:Q=>FreeGroup.norm (r q)) (Finset.mem_univ _)
  have far:J<FreeGroup.norm (f h):=by
    by_contra! hn
    have low:=Nat.mul_le_mul_left K hn
    omega
  have jd:FreeGroup.norm (f (jump π r lift (π g) d))≤J:=
    Finset.le_sup (f:=fun p:Q×Direction E=>FreeGroup.norm (f (jump π r lift p.1 p.2))) (Finset.mem_univ (π g,d))
  simp only [color,part_step,map_mul,firstSide]
  rw [head_after _ _ (lt_of_le_of_lt jd far)]

theorem both [Finite Q] [Finite E] [Finite B] (r1:r 1=1) (f:π.ker≃*FreeGroup B) (b:B→Bool)
    (N:ℕ) (stable:∀g,N≤FreeGroup.norm g → ∀d,color π r lift f b (g*letter d)=color π r lift f b g)
    (v:B):∃p:TreeRay E,color π r lift f b (vertex p N)=b v:=by
  let t:=f.symm (FreeGroup.of v)
  have ne:t.val≠1:=by
    intro h
    have ht:t=1:=Subtype.ext h
    have bad:FreeGroup.of v=1:=by simpa [t] using congrArg f ht
    exact FreeGroup.of_ne_one v bad
  let y:=t.val^(N+1)
  have big:N+1≤FreeGroup.norm y:=power_length ne _
  have yn:y≠1:=by intro eq; simp [eq] at big
  obtain ⟨p,hit⟩:=through y yn
  have keep:color π r lift f b (vertex p (FreeGroup.norm y))=color π r lift f b (vertex p N):=
    (eventual_color (color π r lift f b) N stable).1 p _ (by omega)
  refine ⟨p,keep.symm.trans ?_⟩
  rw [hit]
  have part_eq:part π r lift y=t^(N+1):=by
    apply Subtype.ext
    simp [y,part,show π t.val=1 from t.property,r1]
  simp [color,part_eq,t,firstSide,FreeGroup.toWord_of_pow,List.replicate_succ]

#print axioms bounded
#print axioms both
end WellNestedWordProblem.GraphPair.Whitehead.CoverCut

import WNGraphPairRelativeTreeCut
import WNGraphPairStarMarking
import WNGraphPairFreeProductBasis

namespace WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut
open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision Function
variable {B C U V:Type}

theorem free_star_map (φ:FreeGroup B≃*FreeGroup C) (z:U→FreeGroup B) (chart:FreeStar z):
    FreeStar (fun u=>φ (z u)):=by
  obtain ⟨I,E,fi,fe,de,nt,act,w,m,ns,live,tag,f,inj,g,o,stab,apart,onto,reads⟩:=chart
  refine ⟨I,E,fi,fe,de,nt,act,w,m,ns,live,tag,φ.toMonoidHom.comp f,φ.injective.comp inj,φ g,
    o,stab,apart,onto,?_⟩
  intro i x
  rcases reads i x with h|h
  · left;simpa using congrArg φ h
  · right;simpa using congrArg φ h

theorem cyclic_star_map (φ:FreeGroup B≃*FreeGroup C) (z:U→FreeGroup B) (chart:CyclicStar z):
    CyclicStar (fun u=>φ (z u)):=by
  obtain ⟨non,multi,a,powers⟩:=chart
  refine ⟨non,multi,φ a,fun u=>?_⟩
  obtain ⟨n,nz,h⟩:=powers u
  exact ⟨n,nz,by simpa using congrArg φ h⟩

theorem carried_ends [DecidableEq B] (b:B→Bool) (a:FreeGroup B)
    (carry:∃(k:FreeGroup B)(s:Bool),k⁻¹*a*k∈sideSubgroup b s):EqualEnds b 1 a:=by
  obtain ⟨k,s,h⟩:=carry
  let y:=k⁻¹*a*k
  have eq:k*y*k⁻¹=a:=by dsimp [y];group
  rw [←eq,conjugate_ends]
  by_cases ne:y=1
  · simp [EqualEnds,ne]
  obtain ⟨n,flat⟩:=peripheral_ends b s ne h k 1 1
  exact ⟨n,fun j hj=>by simpa only [mul_one] using flat j hj⟩

variable [Finite B] (t:Rooted V) [MulAction (FreeGroup B) (Upper t)] (z:Upper t→FreeGroup B)
variable (P:V→Type) (p:∀v,P v→FreeGroup B)

/-- A free product decomposition of the actual ambient group relative
to all the marked peripherals is impossible for a cyclic tree with
irreducible free stars or cyclic stars with at least two flags. The
putative factors are arbitrary nontrivial groups. -/
theorem no_relative_free_product {I:Type} [Finite I] (o:I→Upper t)
    (orbits:∀e,∃(i:I)(x:FreeGroup B),x•o i=e) (e₀:Upper t)
    (cyclic:∀e,MulAction.stabilizer (FreeGroup B) e=Subgroup.zpowers (z e))
    (infinite:∀e,¬IsOfFinOrder (z e))
    (charts:∀v,FreeStar (starLabel t z P p v) ∨ CyclicStar (starLabel t z P p v))
    {L R:Type} [Group L] [Group R] [Nontrivial L] [Nontrivial R]
    (e:FreeGroup B≃*Monoid.Coprod L R):
    ¬∀v u,∃k:Monoid.Coprod L R,k⁻¹*e (p v u)*k∈Monoid.Coprod.inl.range ∨
      k⁻¹*e (p v u)*k∈Monoid.Coprod.inr.range:=by
  classical
  intro elliptic
  obtain ⟨C,fc,φ,b,⟨i,hi⟩,⟨j,hj⟩,left,right⟩:=basis_of_factors (MonoidHom.id (FreeGroup B)) injective_id e
  let _:=fc
  let _:=MulAction.compHom (Upper t) φ.symm.toMonoidHom
  let z' (d:Upper t):=φ (z d)
  let p' (v:V) (x:P v):=φ (p v x)
  have eqLabel (v:V):starLabel t z' P p' v=fun u=>φ (starLabel t z P p v u):=by funext u;cases u <;> rfl
  have moved (v:V):FreeStar (starLabel t z' P p' v) ∨ CyclicStar (starLabel t z' P p' v):=by
    rw [eqLabel]
    exact (charts v).imp (free_star_map φ _) (cyclic_star_map φ _)
  have cover (d:Upper t):∃(i:I)(x:FreeGroup C),x•o i=d:=by
    obtain ⟨i,x,h⟩:=orbits d
    refine ⟨i,φ x,?_⟩
    change φ.symm (φ x)•o i=d
    simpa only [MulEquiv.symm_apply_apply] using h
  have inf' (d:Upper t):¬IsOfFinOrder (z' d):=by
    intro small
    have mono:Injective φ.toMonoidHom:=φ.injective
    exact infinite d (mono.isOfFinOrder_iff.mp small)
  obtain ⟨c,all⟩:=relative_tree_cut b t z' P p' o cover e₀
    (fun d=>change_act φ d (z d) (cyclic d)) inf' moved (by
      intro v u
      apply carried_ends
      obtain ⟨k,h⟩:=elliptic v u
      let a:=φ (e.symm k)
      have trans:a⁻¹*p' v u*a=φ (e.symm (k⁻¹*e (p v u)*k)):=by simp [a,p']
      rcases h with ⟨s,hs⟩|⟨s,hs⟩
      · exact ⟨a,true,by rw [trans,←hs];exact left s⟩
      · exact ⟨a,false,by rw [trans,←hs];exact right s⟩)
  have eq:=(all i).trans (all j).symm
  simp [hi,hj] at eq

#print axioms no_relative_free_product
end WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut

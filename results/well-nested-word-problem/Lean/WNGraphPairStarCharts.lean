import WNGraphPairLocalColors
import WNGraphPairCyclicColors
namespace WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut
open WellNestedWordProblem.GraphPair.Whitehead.TreeRay Function
variable {B U:Type} [DecidableEq B] [Finite B]

/-- A free vertex with marked incidences. The rows enumerate actual
orbits, with their full stabilizers (proper peripheral powers are allowed).
The coset position in the ambient free marking enters the label formula. -/
def FreeStar (label:U→FreeGroup B):Prop:=
  ∃(I E:Type) (_:Fintype I) (_:Fintype E) (_:DecidableEq E) (_:Nontrivial E)
    (_:MulAction (FreeGroup E) U) (w:Multiword I E) (_:Minimal w) (_:¬HasFreeSplitting w),
    (∀i,0<(w i).length) ∧ Nonempty (Tag w) ∧
    ∃(f:FreeGroup E→*FreeGroup B) (_:Injective f) (g:FreeGroup B) (o:I→U),
    (∀i,MulAction.stabilizer (FreeGroup E) (o i)=Subgroup.zpowers (eval (w i))) ∧
    (∀i j (x y:FreeGroup E),x•o i=y•o j→i=j) ∧
    (∀u:U,∃(i:I)(x:FreeGroup E),x•o i=u) ∧
    ∀i (x:FreeGroup E),
      let a:=(g*f x)*f (eval (w i))*(g*f x)⁻¹
      label (x•o i)=a ∨ (label (x•o i))⁻¹=a

def CyclicStar (label:U→FreeGroup B):Prop:=
  Nonempty U ∧ (∀u:U,∃v:U,v≠u) ∧
  ∃a:FreeGroup B,∀u:U,∃n:ℤ,n≠0 ∧ label u=a^n

structure StarRule (b:B→Bool) (label:U→FreeGroup B):Prop where
  another : ∀u,¬EqualEnds b 1 (label u) → ∃v,v≠u ∧ ¬EqualEnds b 1 (label v)
  constant : (∀u,EqualEnds b 1 (label u)) →
    ∃c,∀u,label u≠1 → PositiveEnd b (label u) c ∧ PositiveEnd b (label u)⁻¹ c

theorem cyclic_star_rule (label:U→FreeGroup B) (chart:CyclicStar label) (b:B→Bool):StarRule b label:=by
  obtain ⟨⟨u₀⟩,multi,a,power⟩:=chart
  constructor
  · intro u red
    obtain ⟨v,diff⟩:=multi u
    obtain ⟨n,hn,eu⟩:=power u
    obtain ⟨m,hm,ev⟩:=power v
    rw [eu] at red
    exact ⟨v,diff,fun h=>red ((zpow_flat b a n hn).mpr ((zpow_flat b a m hm).mp (ev ▸ h)))⟩
  · intro flat
    obtain ⟨n,hn,eu⟩:=power u₀
    have h:=flat u₀
    rw [eu] at h
    obtain ⟨c,keeps⟩:=powers_one_color b a ((zpow_flat b a n hn).mp h)
    refine ⟨c,fun u _=>?_⟩
    obtain ⟨m,hm,rfl'⟩:=power u
    rw [rfl']; exact keeps _ hm

theorem free_star_rule (label:U→FreeGroup B) (chart:FreeStar label) (b:B→Bool):StarRule b label:=by
  classical
  obtain ⟨I,E,fi,fe,dec,non,act,w,min,ns,live,⟨t₀⟩,f,inj,g,o,stab,apart,onto,reads⟩:=chart
  let _:=fi;let _:=fe;let _:=dec;let _:=non;let _:=act
  constructor
  · intro u hit
    obtain ⟨i,x,rfl⟩:=onto u
    exact vertex_second w min live o stab apart f g b label reads ns inj i x hit
  · intro flat
    obtain ⟨c,shade⟩:=vertex_color w min ns t₀ f inj g b (fun L hit=>
      (incident_cut_iff w min live o stab f g b label reads L).mp hit (flat _))
    refine ⟨c,fun u nonzero=>?_⟩
    obtain ⟨i,x,rfl⟩:=onto u
    let y:=x*eval (w i)*x⁻¹
    have formula:(g*f x)*f (eval (w i))*(g*f x)⁻¹=g*f y*g⁻¹:=by dsimp [y];rw [map_mul,map_mul,map_inv];group
    have rep:∃h:FreeGroup E,label (x•o i)=g*f h*g⁻¹:=by
      rcases reads i x with eq|eq
      · exact ⟨y,eq.trans formula⟩
      · refine ⟨y⁻¹,?_⟩
        have q:=congrArg Inv.inv (eq.trans formula)
        simpa [mul_assoc] using q
    obtain ⟨h,eq⟩:=rep
    have ne:h≠1:=by intro h1;apply nonzero;simp [eq,h1]
    rw [eq,show (g*f h*g⁻¹)⁻¹=g*f h⁻¹*g⁻¹ by simp [mul_assoc]]
    exact ⟨subgroup_end shade inj ne,subgroup_end shade inj (inv_ne_one.mpr ne)⟩

#print axioms free_star_rule
#print axioms cyclic_star_rule
end WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut

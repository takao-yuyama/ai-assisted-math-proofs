import WNGraphPairMinimizedStar
import WNGraphPairStarStabilizers
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

namespace WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut
open Function
variable {I E B H U:Type} [Group H] [Fintype I] [Nonempty I] [Fintype E] [DecidableEq E] [Nontrivial E]
variable [DecidableEq B] [Finite B] [MulAction H U]

/-- Relative indecomposability refers to the actual flag stabilizers,
without any choice of basis, generator, exponent, or representative word. -/
def IndecomposableFlags (H:Type) [Group H] {U I:Type} [MulAction H U] (o:I→U):Prop:=
  ∀(L R:Type) [Group L] [Group R] [Nontrivial L] [Nontrivial R] (e:H≃*Monoid.Coprod L R),
    ¬∀i,∃k:Monoid.Coprod L R,
      (∀h∈MulAction.stabilizer H (o i),k⁻¹*e h*k∈Monoid.Coprod.inl.range) ∨
      (∀h∈MulAction.stabilizer H (o i),k⁻¹*e h*k∈Monoid.Coprod.inr.range)

theorem free_chart_of_stabilizers (ρ:H→*FreeGroup B) (inj:Injective ρ) (label:U→FreeGroup B)
    (fix:∀u,(MulAction.stabilizer H u).map ρ=Subgroup.zpowers (label u))
    (inf_:∀u,¬IsOfFinOrder (label u)) (u:H≃*FreeGroup E) (o:I→U)
    (apart:∀i j (x y:H),x•o i=y•o j→i=j) (onto:∀p:U,∃(i:I)(y:H),y•o i=p)
    (ir:IndecomposableFlags H o):FreeStar label:=by
  choose a values stabilizes using fun i=>lift_generator ρ label fix inj (o i)
  let w (i:I):=(u (a i)).toWord
  have reads (i:I):eval (w i)=u (a i):=by rw [←mk_eval];exact FreeGroup.mk_toWord
  have ns:¬HasFreeSplitting w:=by
    rintro ⟨L,R,gl,gr,nl,nr,e,ell⟩
    apply ir L R (u.trans e)
    intro i
    obtain ⟨k,h⟩:=ell i
    rw [reads] at h
    let θ: H→*Monoid.Coprod L R:=(MulAut.conj k⁻¹).toMonoidHom.comp (u.trans e).toMonoidHom
    have eq (v:H):θ v=k⁻¹*e (u v)*k:=by simp [θ]
    have whole (D:Subgroup (Monoid.Coprod L R)) (one:k⁻¹*e (u (a i))*k∈D):
        ∀h∈MulAction.stabilizer H (o i),k⁻¹*(u.trans e) h*k∈D:=by
      intro v hv
      rw [stabilizes] at hv
      obtain ⟨m,rfl⟩:=Subgroup.mem_zpowers_iff.mp hv
      change k⁻¹*e (u ((a i)^m))*k∈D
      rw [←eq,map_zpow,eq]
      exact D.zpow_mem one _
    exact ⟨k,h.imp (whole _) (whole _)⟩
  refine minimized_star label u a (fun i h=>inf_ (o i) (by rw [←values,h];simp)) w reads ns ρ inj 1 o stabilizes apart onto ?_
  intro i x
  simpa only [one_mul] using read_stabilizers ρ label fix (o i) (a i) (stabilizes i) inf_ x

theorem cyclic_chart_of_stabilizers [IsCyclic H] [Nonempty U] [Nontrivial U]
    (ρ:H→*FreeGroup B) (label:U→FreeGroup B)
    (fix:∀u,(MulAction.stabilizer H u).map ρ=Subgroup.zpowers (label u))
    (inf_:∀u,¬IsOfFinOrder (label u)):CyclicStar label:=by
  obtain ⟨a,gen⟩:=IsCyclic.exists_generator (α:=H)
  refine ⟨inferInstance,fun u=>exists_ne u,ρ a,fun u=>?_⟩
  have mem:label u∈(MulAction.stabilizer H u).map ρ:=(fix u).symm ▸ Subgroup.mem_zpowers _
  obtain ⟨x,_,eq⟩:=mem
  obtain ⟨n,hn⟩:=Subgroup.mem_zpowers_iff.mp (gen x)
  have read:(ρ a)^n=label u:=by rw [←map_zpow,hn,eq]
  refine ⟨n,fun zero=>inf_ u ?_,read.symm⟩
  rw [zero,zpow_zero] at read
  rw [←read];simp

#print axioms free_chart_of_stabilizers
#print axioms cyclic_chart_of_stabilizers
end WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut

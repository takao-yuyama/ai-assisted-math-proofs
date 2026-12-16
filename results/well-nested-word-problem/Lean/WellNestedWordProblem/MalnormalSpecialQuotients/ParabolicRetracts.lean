import WellNestedWordProblem.MalnormalSpecialQuotients.VirtualRetractQuasiconvex
import WellNestedWordProblem.MalnormalSpecialQuotients.ParabolicModel

/-! A restriction of colours at an accepted prefix is a virtual
retract of the original loop group. This also proves quasiconvexity
in every hyperbolic word metric on that group. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

theorem VirtualRetract.pull {A B:Type} [Group A] [Group B] (V:Subgroup A) (J:Subgroup B)
    (f:A→*B) (e:J≃*V) (comm:∀x:J,f (e x).val=x.val) (vr:VirtualRetract J) : VirtualRetract V := by
  obtain ⟨K,idx,inc,r,fix⟩:=vr
  let U:=K.comap f
  have inclusion:V≤U:=by
    intro v hv
    let x:V:=⟨v,hv⟩
    have eq:=comm (e.symm x)
    rw [e.apply_symm_apply] at eq
    change f x.val∈K
    rw [eq]; exact inc (e.symm x).property
  let lift':U→*K:={toFun x:=⟨f x.val,x.property⟩,map_one':=Subtype.ext (map_one f),map_mul' _ _:=Subtype.ext (map_mul f _ _)}
  refine ⟨U,inferInstanceAs (K.comap f).FiniteIndex,inclusion,e.toMonoidHom.comp (r.comp lift'),?_⟩
  intro v
  have eq:lift' (Subgroup.inclusion inclusion v)=Subgroup.inclusion inc (e.symm v):=by
    apply Subtype.ext
    change f v.val=(e.symm v).val
    simpa only [e.apply_symm_apply] using comm (e.symm v)
  change e (r (lift' (Subgroup.inclusion inclusion v)))=v
  rw [eq,fix,e.apply_symm_apply]

namespace LabelRestriction
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Artin
variable {L V:Type} {E:L→L→Prop} (D:L→Prop) (X:Local E V) (o:V)

theorem parabolic_retract [Finite V] {x:V} {c:Artin E} (walk:Path X o c x) :
    VirtualRetract (conjugatedAt D X o c) := by
  let F:loops X o→*Artin (graph E D):=(projection E D).comp ((MulAut.conj c⁻¹).toMonoidHom.comp (loops X o).subtype)
  apply VirtualRetract.pull _ (loops (sublocal D X) x) F (parabolicModel D X o walk) _
    (virtual_retract (sublocal D X) x)
  intro h
  change projection E D (c⁻¹*(c*inclusion E D h.val*c⁻¹)*(c⁻¹)⁻¹)=h.val
  rw [show c⁻¹*(c*inclusion E D h.val*c⁻¹)*(c⁻¹)⁻¹=inclusion E D h.val by group,projection_inclusion]

#print axioms parabolic_retract
end LabelRestriction
end WellNestedWordProblem.MalnormalSpecialQuotients


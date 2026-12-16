import WNGraphPairFreeSplitting
import Mathlib.GroupTheory.GroupAction.ConjAct
namespace WellNestedWordProblem.GraphPair.RelativeVertex
open Monoid
variable {A B F G H:Type} [Group A] [Group B] [Group F] [Group G] [Group H]
variable (e:F≃*Coprod A B) (μ:F→*G) (j:G→*H) (π:H→*G) (section_:∀v,π (j v)=v) (t:H) (inKer:π t=1)

def atA : A→*F:=e.symm.toMonoidHom.comp Coprod.inl
def atB : B→*F:=e.symm.toMonoidHom.comp Coprod.inr
def twisted : F→*H:=
  (Coprod.lift (j.comp (μ.comp (atA e))) ((MulAut.conj t).toMonoidHom.comp (j.comp (μ.comp (atB e))))).comp e.toMonoidHom

theorem onA (a:A) : twisted e μ j t (atA e a)=j (μ (atA e a)) := by simp [twisted,atA]
theorem onB (b:B) : twisted e μ j t (atB e b)=t*j (μ (atB e b))*t⁻¹ := by simp [twisted,atB]

include inKer section_ in
theorem projects (x:F) : π (twisted e μ j t x)=μ x := by
  have hom:((π.comp (twisted e μ j t)).comp e.symm.toMonoidHom)=μ.comp e.symm.toMonoidHom := by
    apply Coprod.hom_ext
    · ext a; change π (twisted e μ j t (atA e a))=μ (atA e a); rw [onA,section_]
    · ext b; change π (twisted e μ j t (atB e b))=μ (atB e b); rw [onB]; simp [inKer,section_]
  simpa using DFunLike.congr_fun hom (e x)

theorem transport (x z:F) (T:H) (h:twisted e μ j t (z⁻¹*x*z)=T*j (μ (z⁻¹*x*z))*T⁻¹) :
    let c:=twisted e μ j t z*T*(j (μ z))⁻¹
    twisted e μ j t x=c*j (μ x)*c⁻¹ := by
  have eq:=congrArg (fun y:H=>twisted e μ j t z*y*(twisted e μ j t z)⁻¹) h
  simpa only [map_mul,map_inv,mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left,mul_inv_cancel_left,inv_mul_cancel,mul_inv_cancel,mul_one] using eq

include inKer section_ in
theorem twist_peripheral (x:F) (elliptic:∃g:Coprod A B,g⁻¹*e x*g∈Coprod.inl.range ∨ g⁻¹*e x*g∈Coprod.inr.range) :
    ∃q:H,π q=1 ∧ twisted e μ j t x=q*j (μ x)*q⁻¹ := by
  obtain ⟨g,mem⟩:=elliptic
  let z:=e.symm g
  have bond:∃T:H,π T=1 ∧ twisted e μ j t (z⁻¹*x*z)=T*j (μ (z⁻¹*x*z))*T⁻¹ := by
    rcases mem with ⟨a,ha⟩|⟨b,hb⟩
    · have id:atA e a=z⁻¹*x*z := by apply e.injective; simpa [atA,z] using ha
      refine ⟨1,map_one _,?_⟩; rw [←id,onA]; simp
    · have id:atB e b=z⁻¹*x*z := by apply e.injective; simpa [atB,z] using hb
      exact ⟨t,inKer,id ▸ onB e μ j t b⟩
  obtain ⟨T,hT,match_⟩:=bond
  refine ⟨twisted e μ j t z*T*(j (μ z))⁻¹,?_,transport e μ j t x z T match_⟩
  simp [hT,section_,projects e μ j π section_ t inKer]

#print axioms twist_peripheral
end WellNestedWordProblem.GraphPair.RelativeVertex

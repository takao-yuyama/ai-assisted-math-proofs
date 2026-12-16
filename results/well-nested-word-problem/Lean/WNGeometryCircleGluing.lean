import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.UnitInterval

/-! Pasting two actual parameterized arcs along their common two
endpoints yields a homeomorphism to the standard complex circle. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open Set
private abbrev T := AddCircle (2:ℝ)
private def upperHalf (x:unitInterval):T:=(x.val:T)

private theorem upper_injective:Function.Injective upperHalf:=by
  let _ : Fact (0<(2:ℝ)):=⟨by norm_num⟩
  have bound (x:unitInterval):x.val∈Ico (0:ℝ) (0+2):=⟨x.property.1,by linarith [x.property.2]⟩
  intro x y same
  exact Subtype.ext ((AddCircle.coe_eq_coe_iff_of_mem_Ico (bound x) (bound y)).mp same)

private theorem half_overlap (x y:unitInterval) (same:upperHalf x= -upperHalf y):
    (x=0 ∧ y=0) ∨ (x=1 ∧ y=1):=by
  have zero:((x.val+y.val:ℝ):T)=0:=by rw [AddCircle.coe_add]; exact eq_neg_iff_add_eq_zero.mp same
  obtain ⟨n,eq⟩:∃n:ℤ,n • (2:ℝ)=x.val+y.val:=(AddCircle.coe_eq_zero_iff _).mp zero
  rw [zsmul_eq_mul] at eq
  have low:(0:ℤ)≤n:=by exact_mod_cast (show (0:ℝ)≤n by linarith [x.property.1,y.property.1])
  have high:n≤(1:ℤ):=by exact_mod_cast (show (n:ℝ)≤1 by linarith [x.property.2,y.property.2])
  rcases (show n=0 ∨ n=1 by omega) with e|e <;> rw [e] at eq <;> norm_num at eq
  · left; constructor <;> apply Subtype.ext <;> change _=(0:ℝ) <;> linarith [x.property.1,y.property.1]
  · right; constructor <;> apply Subtype.ext <;> change _=(1:ℝ) <;> linarith [x.property.2,y.property.2]

private theorem halves_cover (v:T):∃t:unitInterval,v=upperHalf t ∨ v= -upperHalf t:=by
  let _ : Fact (0<(2:ℝ)):=⟨by norm_num⟩
  obtain ⟨z,mem,eq⟩:v∈((↑):ℝ→T) '' Icc (-1) (-1+2):=(AddCircle.coe_image_Icc_eq (2:ℝ) (-1)).symm ▸ mem_univ v
  by_cases pos:0≤z
  · exact ⟨⟨z,pos,by linarith [mem.2]⟩,Or.inl eq.symm⟩
  · refine ⟨⟨-z,by linarith,by linarith [mem.1]⟩,Or.inr ?_⟩
    change v= -((-z:ℝ):T); rw [AddCircle.coe_neg,neg_neg]; exact eq.symm

variable {X:Type} [TopologicalSpace X] [CompactSpace X]
theorem two_arcs_circle (K L:Set X) (kc:IsClosed K) (lc:IsClosed L) (full:K∪L=univ)
    (p q:X) (seam:K∩L={p,q}) (k:K≃ₜunitInterval) (l:L≃ₜunitInterval)
    (pk:p∈K) (qk:q∈K) (pl:p∈L) (ql:q∈L)
    (kp:k ⟨p,pk⟩=0) (kq:k ⟨q,qk⟩=1) (lp:l ⟨p,pl⟩=0) (lq:l ⟨q,ql⟩=1):Nonempty (X≃ₜCircle):=by
  classical
  have member (x:X) (out:x∉K):x∈L:=((full.symm ▸ mem_univ x):x∈K∪L).resolve_left out
  let f (x:X):T:=if hx:x∈K then upperHalf (k ⟨x,hx⟩) else -upperHalf (l ⟨x,member x hx⟩)
  have left (x:K):f x.val=upperHalf (k x):=by simp only [f,x.property, ↓reduceDIte]
  have right (x:L):f x.val= -upperHalf (l x):=by
    by_cases h:x.val∈K
    · rw [left ⟨x.val,h⟩]
      have ends:x.val∈({p,q}:Set X):=seam ▸ (show x.val∈K∩L from ⟨h,x.property⟩)
      rcases (show x.val=p ∨ x.val=q from ends) with e|e
      · have xk:(⟨x.val,h⟩:K)=⟨p,pk⟩:=Subtype.ext e; have xl:x=⟨p,pl⟩:=Subtype.ext e
        rw [xk,xl,kp,lp]; simp [upperHalf]
      · have xk:(⟨x.val,h⟩:K)=⟨q,qk⟩:=Subtype.ext e; have xl:x=⟨q,ql⟩:=Subtype.ext e
        rw [xk,xl,kq,lq]; apply eq_neg_iff_add_eq_zero.mpr
        change ((1:ℝ):T)+((1:ℝ):T)=0
        rw [←AddCircle.coe_add,show (1:ℝ)+1=2 by norm_num,AddCircle.coe_period]
    · simp only [f,h,↓reduceDIte]
  have uc:Continuous upperHalf:=(AddCircle.continuous_mk' (2:ℝ)).comp continuous_subtype_val
  have cK:ContinuousOn f K:=continuousOn_iff_continuous_domRestrict.mpr (by
    have e:K.domRestrict f=upperHalf ∘ k:=funext left; rw [e]; exact uc.comp k.continuous)
  have cL:ContinuousOn f L:=continuousOn_iff_continuous_domRestrict.mpr (by
    have e:L.domRestrict f= -(upperHalf ∘ l):=funext right; rw [e]; exact (uc.comp l.continuous).neg)
  have con:Continuous f:=continuousOn_univ.mp (full ▸ cK.union_of_isClosed cL kc lc)
  have crossed {a:K} {b:L} (same:upperHalf (k a)= -upperHalf (l b)):a.val=b.val:=by
    rcases half_overlap (k a) (l b) same with ⟨ak,bl⟩|⟨ak,bl⟩
    · exact (congrArg Subtype.val (k.injective (ak.trans kp.symm))).trans (congrArg Subtype.val (l.injective (bl.trans lp.symm))).symm
    · exact (congrArg Subtype.val (k.injective (ak.trans kq.symm))).trans (congrArg Subtype.val (l.injective (bl.trans lq.symm))).symm
  have inj:Function.Injective f:=by
    intro a b eq
    rcases (show a∈K∪L from full.symm ▸ mem_univ a) with ak|al <;> rcases (show b∈K∪L from full.symm ▸ mem_univ b) with bk|bl
    · exact congrArg Subtype.val (k.injective (upper_injective ((left ⟨a,ak⟩).symm.trans (eq.trans (left ⟨b,bk⟩)))))
    · exact crossed ((left ⟨a,ak⟩).symm.trans (eq.trans (right ⟨b,bl⟩)))
    · exact (crossed ((left ⟨b,bk⟩).symm.trans (eq.symm.trans (right ⟨a,al⟩)))).symm
    · exact congrArg Subtype.val (l.injective (upper_injective (neg_inj.mp ((right ⟨a,al⟩).symm.trans (eq.trans (right ⟨b,bl⟩))))))
  have onto:Function.Surjective f:=by
    intro w; obtain ⟨v,e|e⟩:=halves_cover w
    · refine ⟨(k.symm v).val,(left _).trans ?_⟩; rw [k.apply_symm_apply,e]
    · refine ⟨(l.symm v).val,(right _).trans ?_⟩; rw [l.apply_symm_apply,e]
  exact ⟨(IsHomeomorph.homeomorph f (isHomeomorph_iff_continuous_bijective.mpr ⟨con,inj,onto⟩)).trans
    (AddCircle.homeomorphCircle (show (2:ℝ)≠0 by norm_num))⟩

#print axioms two_arcs_circle
end WellNestedWordProblem.Geometry.RayBoundary

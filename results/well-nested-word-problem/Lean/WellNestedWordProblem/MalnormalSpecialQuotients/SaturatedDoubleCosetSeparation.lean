import WellNestedWordProblem.MalnormalSpecialQuotients.WallContactFiberSeparation
import WellNestedWordProblem.MalnormalSpecialQuotients.FourProductSeparation

/-! Intersecting two left-saturated double cosets with common
outer groups is tested by one four-factor product. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

open scoped Pointwise
noncomputable section

variable {G : Type} [Group G]

def saturatedDoubleCoset (P A B : Subgroup G) (t : G) : Set G :=
  (P : Set G)*doubleCosetSet A B t

theorem mem_saturatedDoubleCoset {P A B : Subgroup G} {t x : G} :
    x∈saturatedDoubleCoset P A B t ↔
      ∃ p∈P, ∃ a∈A, ∃ b∈B, p*(a*t*b)=x := by
  constructor
  · intro found
    obtain ⟨p,hp,y,hy,read⟩ := Set.mem_mul.mp found
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_doubleCosetSet.mp hy
    exact ⟨p,hp,a,ha,b,hb,read⟩
  · rintro ⟨p,hp,a,ha,b,hb,read⟩
    exact Set.mem_mul.mpr ⟨p,hp,_,mem_doubleCosetSet.mpr ⟨a,ha,b,hb,rfl⟩,read⟩

theorem finite_separation_of_disjoint_saturated_double_cosets (P A B Q : Subgroup G) (t u : G)
    (disjoint : Disjoint (saturatedDoubleCoset P A Q t) (saturatedDoubleCoset P B Q u))
    (sep : SubsetSeparable ((A : Set G)*((P : Set G)*((B : Set G)*
      (Q.map (MulAut.conj u).toMonoidHom : Set G))))) :
    ∃ N : FiniteIndexNormalSubgroup G,
      ImagesDisjoint N (saturatedDoubleCoset P A Q t) (saturatedDoubleCoset P B Q u) := by
  let target := t*u⁻¹
  let Q' := Q.map (MulAut.conj u).toMonoidHom
  let S := (A : Set G)*((P : Set G)*((B : Set G)*(Q' : Set G)))
  have missing : target∉S := by
    intro member
    obtain ⟨a,ha,r,hr,eq⟩ := Set.mem_mul.mp member
    obtain ⟨p,hp,s,hs,read⟩ := Set.mem_mul.mp hr
    obtain ⟨b,hb,c,⟨q,hq,at_⟩,rfl⟩ := Set.mem_mul.mp hs
    change u*q*u⁻¹=c at at_
    have form : t=a*(p*(b*(u*q))) := by
      have moved := congrArg (· * u) eq
      rw [show target*u=t by dsimp [target]; group,←read,←at_] at moved
      exact moved.symm.trans (by group)
    have same : p*(b*u*q)=a⁻¹*t := by rw [form]; group
    have one : a⁻¹*t∈saturatedDoubleCoset P A Q t := mem_saturatedDoubleCoset.mpr
      ⟨1,P.one_mem,a⁻¹,A.inv_mem ha,1,Q.one_mem,by rw [one_mul,mul_one]⟩
    have two : a⁻¹*t∈saturatedDoubleCoset P B Q u := mem_saturatedDoubleCoset.mpr
      ⟨p,hp,b,hb,q,hq,same⟩
    exact (Set.disjoint_left.mp disjoint) one two
  obtain ⟨N,avoid⟩ := sep target missing
  let q := QuotientGroup.mk' N.toSubgroup
  refine ⟨N,?_⟩
  intro x hx y hy collision
  obtain ⟨p,hp,a,ha,c,hc,rfl⟩ := mem_saturatedDoubleCoset.mp hx
  obtain ⟨r,hr,b,hb,d,hd,rfl⟩ := mem_saturatedDoubleCoset.mp hy
  let last := u*(d*c⁻¹)*u⁻¹
  have inLast : last∈Q' := ⟨d*c⁻¹,Q.mul_mem hd (Q.inv_mem hc),rfl⟩
  have member : a⁻¹*((p⁻¹*r)*(b*last))∈S := Set.mul_mem_mul (A.inv_mem ha)
    (Set.mul_mem_mul (P.mul_mem (P.inv_mem hp) hr) (Set.mul_mem_mul hb inLast))
  apply avoid.avoid_matching_product member
  change q (t*u⁻¹)=q (a⁻¹*((p⁻¹*r)*(b*(u*(d*c⁻¹)*u⁻¹))))
  have hit : q (p*(a*t*c))=q (r*(b*u*d)) := collision
  have moved := congrArg (fun x => (q a)⁻¹*(q p)⁻¹*x*(q c)⁻¹*(q u)⁻¹) hit
  simp only [map_mul,map_inv] at moved ⊢
  convert moved using 1 <;> group

end
end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.finite_separation_of_disjoint_saturated_double_cosets

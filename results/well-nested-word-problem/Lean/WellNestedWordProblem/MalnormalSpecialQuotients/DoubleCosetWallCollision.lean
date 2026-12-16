import WellNestedWordProblem.MalnormalSpecialQuotients.SubsetSeparation

/-! Double cosets with a common subgroup on the right can be
separated by a three-subgroup product test. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

open scoped Pointwise
variable {G : Type} [Group G]

def doubleCosetSet (A B : Subgroup G) (g : G) : Set G :=
  (A : Set G)*({g} : Set G)*(B : Set G)

theorem mem_doubleCosetSet {A B : Subgroup G} {g x : G} :
    x∈doubleCosetSet A B g ↔ ∃ a∈A, ∃ b∈B, a*g*b=x := by
  constructor
  · intro inside
    obtain ⟨u,hu,b,hb,rfl⟩ := Set.mem_mul.mp inside
    obtain ⟨a,ha,g',hg,rfl⟩ := Set.mem_mul.mp hu
    have eq : g'=g := Set.mem_singleton_iff.mp hg
    subst g'
    exact ⟨a,ha,b,hb,rfl⟩
  · rintro ⟨a,ha,b,hb,rfl⟩
    exact Set.mem_mul.mpr ⟨a*g,Set.mem_mul.mpr ⟨a,ha,g,Set.mem_singleton _,rfl⟩,b,hb,rfl⟩

def ImagesDisjoint (N : FiniteIndexNormalSubgroup G) (S T : Set G) : Prop :=
  ∀ x∈S, ∀ y∈T, (QuotientGroup.mk' N.toSubgroup) x ≠ (QuotientGroup.mk' N.toSubgroup) y

theorem ImagesDisjoint.refine {N K : FiniteIndexNormalSubgroup G} {S T : Set G}
    (h : ImagesDisjoint N S T) (inc : K.toSubgroup≤N.toSubgroup) : ImagesDisjoint K S T := by
  intro x hx y hy equal
  exact h x hx y hy (QuotientGroup.eq.mpr (inc (QuotientGroup.eq.mp equal)))

/-- If two double cosets with the same right subgroup are disjoint,
separating the corresponding product of three conjugated factors
preserves their disjointness in a finite quotient. -/
theorem finite_separation_of_disjoint_double_cosets (A B P : Subgroup G) (r s : G)
    (disj : Disjoint (doubleCosetSet A P r) (doubleCosetSet B P s))
    (sep : SubsetSeparable
      ((A.map (MulAut.conj r⁻¹).toMonoidHom : Set G)*
        ((P : Set G)*(B.map (MulAut.conj s⁻¹).toMonoidHom : Set G)))) :
    ∃ N : FiniteIndexNormalSubgroup G, ImagesDisjoint N (doubleCosetSet A P r) (doubleCosetSet B P s) := by
  let A' := A.map (MulAut.conj r⁻¹).toMonoidHom
  let B' := B.map (MulAut.conj s⁻¹).toMonoidHom
  have miss : r⁻¹*s∉(A' : Set G)*((P : Set G)*(B' : Set G)) := by
    intro inside
    obtain ⟨a',ha',u,hu,eq⟩ := Set.mem_mul.mp inside
    obtain ⟨p,hp,b',hb',rfl⟩ := Set.mem_mul.mp hu
    obtain ⟨a,ha,eqA⟩ := ha'
    obtain ⟨b,hb,eqB⟩ := hb'
    simp only [MulEquiv.coe_toMonoidHom,MulAut.conj_apply,inv_inv] at eqA eqB
    have same : a*r*p=b⁻¹*s := by
      calc
        a*r*p = r*((r⁻¹*a*r)*(p*(s⁻¹*b*s)))*s⁻¹*b⁻¹*s := by group
        _ = b⁻¹*s := by rw [eqA,eqB,eq]; group
    exact (Set.disjoint_left.mp disj) (mem_doubleCosetSet.mpr ⟨a,ha,p,hp,rfl⟩)
      (mem_doubleCosetSet.mpr ⟨b⁻¹,B.inv_mem hb,1,P.one_mem,by rw [mul_one,same]⟩)
  obtain ⟨N,found⟩ := sep (r⁻¹*s) miss
  refine ⟨N,?_⟩
  intro x hx y hy same
  obtain ⟨a,ha,p,hp,rfl⟩ := mem_doubleCosetSet.mp hx
  obtain ⟨b,hb,t,ht,rfl⟩ := mem_doubleCosetSet.mp hy
  let q := QuotientGroup.mk' N.toSubgroup
  let z := (r⁻¹*a*r)*((p*t⁻¹)*(s⁻¹*b⁻¹*s))
  have inSet : z∈(A' : Set G)*((P : Set G)*(B' : Set G)) :=
    Set.mem_mul.mpr ⟨r⁻¹*a*r,⟨a,ha,by simp⟩,_,Set.mem_mul.mpr
      ⟨p*t⁻¹,P.mul_mem hp (P.inv_mem ht),s⁻¹*b⁻¹*s,⟨b⁻¹,B.inv_mem hb,by simp⟩,rfl⟩,rfl⟩
  have same' : q (a*r*p)=q (b*s*t) := same
  have test : q (r⁻¹*s)=q z := by
    let f (x : G) := r⁻¹*x*(t⁻¹*s⁻¹*b⁻¹*s)
    have left : f (b*s*t)=r⁻¹*s := by dsimp [f]; group
    have right : f (a*r*p)=z := by dsimp [f,z]; group
    rw [←left,←right]
    change q (r⁻¹*(b*s*t)*(t⁻¹*s⁻¹*b⁻¹*s))=q (r⁻¹*(a*r*p)*(t⁻¹*s⁻¹*b⁻¹*s))
    simp only [map_mul] at same' ⊢
    rw [same']
  exact found.avoid_matching_product inSet test

end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.finite_separation_of_disjoint_double_cosets

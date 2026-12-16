import WellNestedWordProblem.MalnormalSpecialQuotients.WallContactFiberSeparation

/-! Products of wall stabilizers separate simultaneous transports of
two walls. Finite lists of distinct diagonal orbits therefore stay
distinct when the walls are projected to a finite normal cover. -/
namespace WellNestedWordProblem.CubicalGeometry.WallColoring

open WellNestedWordProblem.MalnormalSpecialQuotients
open scoped Pointwise
variable {G W : Type} [Group G] [MulAction G W]

/-- One ambient element transports both named walls after allowing
independent translations by the covering subgroup. -/
def SamePairOver (N : Subgroup G) (a b : W×W) : Prop :=
  ∃ g : G, (∃ k∈N,(k*g) • a.1=b.1) ∧ (∃ k∈N,(k*g) • a.2=b.2)

theorem pair_separation_of_stabilizer_product (a b : W×W)
    (different : ¬∃ g : G,g • a.1=b.1 ∧ g • a.2=b.2)
    (sep : SubsetSeparable
      ((MulAction.stabilizer G a.1 : Set G)*(MulAction.stabilizer G a.2 : Set G))) :
    ∃ N : FiniteIndexNormalSubgroup G, ¬ SamePairOver N.toSubgroup a b := by
  classical
  by_cases left : ∃x : G,x • a.1=b.1
  · by_cases right : ∃y : G,y • a.2=b.2
    · obtain ⟨x,xread⟩ := left
      obtain ⟨y,yread⟩ := right
      have excluded : x⁻¹*y∉(MulAction.stabilizer G a.1 : Set G)*(MulAction.stabilizer G a.2 : Set G) := by
        rintro member
        obtain ⟨s,hs,t,ht,eq⟩ := Set.mem_mul.mp member
        have xs : (x*s) • a.1=b.1 := by rw [mul_smul,(MulAction.mem_stabilizer_iff.mp hs),xread]
        have xt : x*s=y*t⁻¹ := by
          calc
            _ = x*(s*t)*t⁻¹ := by group
            _ = _ := by rw [eq,mul_inv_cancel_left]
        have ys : (y*t⁻¹) • a.2=b.2 := by
          rw [mul_smul,(MulAction.mem_stabilizer_iff.mp ((MulAction.stabilizer G a.2).inv_mem ht)),yread]
        exact different ⟨x*s,xs,xt.symm ▸ ys⟩
      obtain ⟨N,avoids⟩ := sep _ excluded
      refine ⟨N,?_⟩
      rintro ⟨g,⟨k,nk,whereK⟩,⟨l,nl,whereL⟩⟩
      let s := x⁻¹*(k*g)
      let t := y⁻¹*(l*g)
      have hs : s∈MulAction.stabilizer G a.1 := MulAction.mem_stabilizer_iff.mpr (by
        rw [show s=x⁻¹*(k*g) from rfl,mul_smul,whereK,←xread,inv_smul_smul])
      have ht : t∈MulAction.stabilizer G a.2 := MulAction.mem_stabilizer_iff.mpr (by
        rw [show t=y⁻¹*(l*g) from rfl,mul_smul,whereL,←yread,inv_smul_smul])
      let π := QuotientGroup.mk' N.toSubgroup
      have kπ : π k=1 := (QuotientGroup.eq_one_iff (N:=N.toSubgroup) k).mpr nk
      have lπ : π l=1 := (QuotientGroup.eq_one_iff (N:=N.toSubgroup) l).mpr nl
      have collapse : π (x⁻¹*y)=π (s*t⁻¹) := by
        simp only [s,t,map_mul,map_inv,kπ,lπ,one_mul]
        group
      exact avoids.avoid_matching_product
        (Set.mem_mul.mpr ⟨s,hs,t⁻¹,(MulAction.stabilizer G a.2).inv_mem ht,rfl⟩) collapse
    · exact ⟨FiniteIndexNormalSubgroup.ofSubgroup (⊤ : Subgroup G),fun ⟨g,_,l,_,hl⟩ => right ⟨l*g,hl⟩⟩
  · exact ⟨FiniteIndexNormalSubgroup.ofSubgroup (⊤ : Subgroup G),fun ⟨g,⟨k,_,hk⟩,_⟩ => left ⟨k*g,hk⟩⟩

theorem SamePairOver.refine {N N' : Subgroup G} {a b : W×W} (inc : N≤N') :
    SamePairOver N a b → SamePairOver N' a b := by
  rintro ⟨g,⟨k,hk,e⟩,⟨l,hl,f⟩⟩
  exact ⟨g,⟨k,inc hk,e⟩,⟨l,inc hl,f⟩⟩

theorem SamePairOver.untranslate (N : FiniteIndexNormalSubgroup G) {a b : W×W} (g h : G) :
    SamePairOver N.toSubgroup (g • a.1,g • a.2) (h • b.1,h • b.2) →
      SamePairOver N.toSubgroup a b := by
  rintro ⟨t,⟨k,hk,left⟩,⟨l,hl,right⟩⟩
  refine ⟨h⁻¹*t*g,⟨h⁻¹*k*h,?_ ,?_⟩,⟨h⁻¹*l*h,?_ ,?_⟩⟩
  · simpa only [inv_inv] using N.isNormal'.conj_mem k hk h⁻¹
  · have formula : (h⁻¹*k*h)*(h⁻¹*t*g)=h⁻¹*((k*t)*g) := by group
    rw [formula,mul_smul,mul_smul,left,inv_smul_smul]
  · simpa only [inv_inv] using N.isNormal'.conj_mem l hl h⁻¹
  · have formula : (h⁻¹*l*h)*(h⁻¹*t*g)=h⁻¹*((l*t)*g) := by group
    rw [formula,mul_smul,mul_smul,right,inv_smul_smul]

theorem finite_cover_separates_pair_orbit_banks {I J : Type} [Finite I] [Finite J]
    (pos : I→W×W) (neg : J→W×W) (given : FiniteIndexNormalSubgroup G)
    (different : ∀ i j,¬∃ g : G,g • (pos i).1=(neg j).1 ∧ g • (pos i).2=(neg j).2)
    (sep : ∀ i,SubsetSeparable
      ((MulAction.stabilizer G (pos i).1 : Set G)*(MulAction.stabilizer G (pos i).2 : Set G))) :
    ∃ N : FiniteIndexNormalSubgroup G,N.toSubgroup≤given.toSubgroup ∧
      ∀ i j (g h : G),¬SamePairOver N.toSubgroup
        (g • (pos i).1,g • (pos i).2) (h • (neg j).1,h • (neg j).2) := by
  have each (p : I×J) := pair_separation_of_stabilizer_product (pos p.1) (neg p.2)
    (different p.1 p.2) (sep p.1)
  choose B rejects using each
  obtain ⟨N,below,refined⟩ := common_normal_refinement given B
  exact ⟨N,below,fun i j g h same =>
    rejects (i,j) ((SamePairOver.untranslate N g h same).refine (refined (i,j)))⟩

end WellNestedWordProblem.CubicalGeometry.WallColoring

#print axioms WellNestedWordProblem.CubicalGeometry.WallColoring.finite_cover_separates_pair_orbit_banks

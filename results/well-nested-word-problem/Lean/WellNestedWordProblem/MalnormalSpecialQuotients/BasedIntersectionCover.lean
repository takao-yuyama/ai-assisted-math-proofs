import WellNestedWordProblem.MalnormalSpecialQuotients.SubsetSeparation
import WellNestedWordProblem.MalnormalSpecialQuotients.QuotientTree

/-! The double-coset tests used for based connected intersections.
The cover contains the stabilizer of the first subcomplex, so its
based elevation keeps the same quotient by that stabilizer. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

open scoped Pointwise
open WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling (vertex)
noncomputable section

variable {G W I J : Type} [Group G] [MulAction G W]

def orbitBank (P : Subgroup G) (u : I→W) : Set W :=
  {x | ∃ i : I, ∃ p : P, p.val • u i=x}

theorem orbit_bank_stable (P : Subgroup G) (u : I→W) (g : P) {x : W}
    (hx : x∈orbitBank P u) : g.val • x∈orbitBank P u := by
  obtain ⟨i,h,rfl⟩ := hx
  exact ⟨i,g*h,mul_smul g.val h.val (u i)⟩

/-- In the specified finite cover a translate of the second bank
can meet the first only through a product of their two groups. -/
theorem finite_cover_for_based_translates [Finite I] [Finite J]
    (free : ∀ (w : W) (g h : G), g • w=h • w → g=h)
    (P Q : Subgroup G) (u : I→W) (v : J→W)
    (sep : SubsetSeparable ((P : Set G)*(Q : Set G)))
    (given : FiniteIndexNormalSubgroup G) :
    ∃ N : FiniteIndexNormalSubgroup G, N.toSubgroup≤given.toSubgroup ∧
      ∀ k∈saturation P N, ∀ x∈orbitBank P u, ∀ y∈orbitBank Q v, k • y=x →
        ∃ (p : P) (q : Q), p.val*q.val=k := by
  classical
  let Matches (i : I) (j : J) := ∃ (p : P) (q : Q), p.val • u i=q.val • v j
  let Test := {a : I×J // (∃ g : G, g • v a.2=u a.1) ∧ ¬ Matches a.1 a.2}
  let read (a : Test) := a.property.1.choose
  have outside (a : Test) : read a ∉ (P : Set G)*(Q : Set G) := by
    intro product
    obtain ⟨p,hp,q,hq,eq⟩ := Set.mem_mul.mp product
    apply a.property.2
    refine ⟨⟨p⁻¹,P.inv_mem hp⟩,⟨q,hq⟩,?_⟩
    have moves : read a • v a.val.2=u a.val.1 := a.property.1.choose_spec
    rw [←eq,mul_smul] at moves
    change p⁻¹ • u a.val.1=q • v a.val.2
    rw [←moves,inv_smul_smul]
  obtain ⟨N,below,excludes⟩ := separate_finite_family given (fun _ : Test => (P : Set G)*(Q : Set G))
    read (fun a => sep (read a) (outside a))
  refine ⟨N,below,?_⟩
  rintro k hk x ⟨i,p,readX⟩ y ⟨j,q,readY⟩ readK
  have moves : (p.val⁻¹*k*q.val) • v j=u i := by
    rw [←readX,←readY] at readK
    rw [mul_smul,mul_smul,readK,inv_smul_smul]
  by_cases yes : Matches i j
  · obtain ⟨a,b,h⟩ := yes
    have same : (a.val⁻¹*b.val) • v j=u i := by
      rw [mul_smul,←h,inv_smul_smul]
    have read := free (v j) _ _ (same.trans moves.symm)
    refine ⟨p*a⁻¹,b*q⁻¹,?_⟩
    change (p.val*a.val⁻¹)*(b.val*q.val⁻¹)=k
    calc
      _ = p.val*(a.val⁻¹*b.val)*q.val⁻¹ := by group
      _ = k := by rw [read]; group
  · let a : Test := ⟨(i,j),⟨⟨_,moves⟩,yes⟩⟩
    have e : read a=p.val⁻¹*k*q.val :=
      free (v j) _ _ ((a.property.1.choose_spec : read a • v j=u i).trans moves.symm)
    have inside : p.val⁻¹*k∈saturation P N := by
      exact (saturation P N).mul_mem
        ((saturation P N).inv_mem (subgroup_le_saturation P N p.property)) hk
    obtain ⟨r,hr,sameClass⟩ := saturation_same_class inside
    have readProduct : (QuotientGroup.mk' N.toSubgroup) (read a) =
        (QuotientGroup.mk' N.toSubgroup) (r*q.val) := by
      rw [e,map_mul (QuotientGroup.mk' N.toSubgroup) (p.val⁻¹*k) q.val,
        map_mul (QuotientGroup.mk' N.toSubgroup) r q.val,sameClass]
    exact ((excludes a).avoid_matching_product (Set.mem_mul.mpr ⟨r,hr,q.val,q.property,rfl⟩)
      readProduct).elim

/-- A matching of two orbit banks in the based quotient can
only occur in the image of their intersection. -/
theorem finite_cover_for_based_intersection [Finite I] [Finite J]
    (free : ∀ (w : W) (g h : G), g • w=h • w → g=h)
    (P Q : Subgroup G) (u : I→W) (v : J→W)
    (sep : SubsetSeparable ((P : Set G)*(Q : Set G)))
    (given : FiniteIndexNormalSubgroup G) :
    ∃ N : FiniteIndexNormalSubgroup G, N.toSubgroup≤given.toSubgroup ∧
      ∀ K : Subgroup G, P≤K → K≤saturation P N →
        letI := MulAction.compHom W K.subtype
        let z := vertex (V := W) K
        z '' orbitBank P u ∩ z '' orbitBank Q v = z '' (orbitBank P u ∩ orbitBank Q v) := by
  obtain ⟨N,below,factors⟩ := finite_cover_for_based_translates free P Q u v sep given
  refine ⟨N,below,?_⟩
  intro K inc within
  let _ := MulAction.compHom W K.subtype
  let z := vertex (V := W) K
  refine Set.Subset.antisymm ?_ (by
    rintro b ⟨a,⟨hA,hB⟩,rfl⟩
    exact ⟨⟨a,hA,rfl⟩,⟨a,hB,rfl⟩⟩)
  rintro b ⟨⟨x,hx,readX⟩,⟨y,hy,readY⟩⟩
  have same : z x=z y := readX.trans readY.symm
  obtain ⟨k,readK⟩ := Quotient.exact same
  obtain ⟨p,q,h⟩ := factors k.val (within k.property) x hx y hy readK
  let w := p.val⁻¹ • x
  have hy' : w=q.val • y := by
    change p.val⁻¹ • x=q.val • y
    have move : k.val • y=x := readK
    rw [←move,←h,mul_smul,inv_smul_smul]
  refine ⟨w,⟨orbit_bank_stable P u p⁻¹ hx,hy'.symm ▸ orbit_bank_stable Q v q hy⟩,?_⟩
  exact (TreeFilling.vertex_smul (⟨p.val⁻¹,inc (P.inv_mem p.property)⟩ : K) x).trans readX

theorem projected_induced_preconnected {U : Type} (f : W→U)
    {X : SimpleGraph W} {A : Set W} (joined : (X.induce A).Preconnected) :
    ((X.map f).induce (f '' A)).Preconnected := by
  let put (a : A) : (f '' A) := ⟨f a.val,⟨a.val,a.property,rfl⟩⟩
  have next {a b : A} (h : (X.induce A).Adj a b) :
      ((X.map f).induce (f '' A)).Reachable (put a) (put b) := by
    by_cases eq : f a.val=f b.val
    · have equal : put a=put b := Subtype.ext eq
      rw [equal]
    · exact (show ((X.map f).induce (f '' A)).Adj (put a) (put b) from
        (SimpleGraph.map_adj' f X _ _).mpr ⟨eq,_,_,h,rfl,rfl⟩).reachable
  have mapped {a b : A} (p : (X.induce A).Walk a b) :
      ((X.map f).induce (f '' A)).Reachable (put a) (put b) := by
    induction p with
    | nil => exact .refl _
    | cons e p ih => exact (next e).trans ih
  rintro ⟨_,a,ha,rfl⟩ ⟨_,b,hb,rfl⟩
  obtain ⟨p⟩ := joined ⟨a,ha⟩ ⟨b,hb⟩
  exact mapped p

/-- The based portions with a connected physical intersection
can be lifted with a connected intersection in a finite cover. -/
theorem finite_cover_for_connected_based_intersection [Finite I] [Finite J]
    (free : ∀ (w : W) (g h : G), g • w=h • w → g=h)
    (P Q : Subgroup G) (u : I→W) (v : J→W) (X : SimpleGraph W)
    (joined : (X.induce (orbitBank P u ∩ orbitBank Q v)).Preconnected)
    (sep : SubsetSeparable ((P : Set G)*(Q : Set G))) :
    ∃ K : Subgroup G, K.FiniteIndex ∧ P≤K ∧
      letI := MulAction.compHom W K.subtype
      let z := vertex (V := W) K
      ((X.map z).induce (z '' orbitBank P u ∩ z '' orbitBank Q v)).Preconnected := by
  obtain ⟨N,_,work⟩ := finite_cover_for_based_intersection free P Q u v sep
    (FiniteIndexNormalSubgroup.ofSubgroup (⊤ : Subgroup G))
  let K := saturation P N
  let _ := MulAction.compHom W K.subtype
  let z := vertex (V := W) K
  refine ⟨K,inferInstance,subgroup_le_saturation P N,?_⟩
  have eq := work K (subgroup_le_saturation P N) le_rfl
  change z '' orbitBank P u ∩ z '' orbitBank Q v = z '' (orbitBank P u ∩ orbitBank Q v) at eq
  change ((X.map z).induce (z '' orbitBank P u ∩ z '' orbitBank Q v)).Preconnected
  rw [eq]
  exact projected_induced_preconnected z joined

end
end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.finite_cover_for_based_translates
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.finite_cover_for_based_intersection
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.finite_cover_for_connected_based_intersection

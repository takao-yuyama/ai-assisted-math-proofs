import WNGeodesicPairLanguage
import WNPlaneSyllableDifferences

namespace WellNestedWordProblem.GeodesicPairs
open WellNestedMCFG WNPlane MullerSchupp.GrammarDifferences
attribute [local instance] WNPlane.projectInstance
variable {A B G H:Type} [Group G] [Group H] {e:A→G}

private def weight : Sum B A → Nat×Nat := Sum.elim (fun _=>(0,1)) (fun _=>(1,0))

private theorem sizes (u:List B) (v:List A) :
    MCFG.value weight (pair u v) = (v.length,u.length) := by
  have l : MCFG.value (weight (A:=A)) (u.map Sum.inl) = (0,u.length) := by
    induction u with
    | nil => rfl
    | cons b u ih =>
      rw [List.map_cons,MCFG.value_cons,ih]; ext <;> simp [weight,Nat.add_comm]
  have r : MCFG.value (weight (B:=B)) (v.map Sum.inr) = (v.length,0) := by
    induction v with
    | nil => rfl
    | cons b v ih =>
      rw [List.map_cons,MCFG.value_cons,ih]; ext <;> simp [weight,Nat.add_comm]
  rw [pair,MCFG.value_append,l,r]
  simp

private theorem meaning (b:B→H) (i:H→*G) (u:List B) (v:List A) :
    read (Sum.elim (fun x=>i (b x)) e) (pair u v) = i ((u.map b).prod)*(v.map e).prod := by
  rw [WNPlane.ShortCoset.read_eval]
  simp [pair,List.map_map,Function.comp_def,map_list_prod]

theorem bounded_paths [Finite B] (m:TreeAdjoiningLanguages.MonoidWordMarking.Marking e) (wp:IsWellNestedMCFL {w | read e w=1})
    (b:B→H) (i:H→*G) (inj:Function.Injective i) (R:B→B→Prop)
    (sz:H→Nat) (proper:∀u:List B,u.IsChain R → u.length ≤ sz ((u.map b).prod)) :
    ∃K:Nat,∀(u:List B)(v:List A),u.IsChain R → i ((u.map b).prod)*(v.map e).prod=1 →
      u.length ≤ K*(v.length+1) := by
  classical
  let _ : Finite A := finite_of_list m.letters m.all
  let _ : Fintype (Sum B A) := Fintype.ofFinite _
  let _ : Fintype A := Fintype.ofFinite _
  let lab := Sum.elim (fun t=>i (b t)) e
  let L : WellNestedMCFG.Language (Sum B A) := {w | read lab w=1 ∧ w.IsChain (adjacency R)}
  have marked := word_problem_pull m Finset.univ.toList (fun _=>Finset.mem_toList.mpr (Finset.mem_univ _)) lab wp
  have mc : IsWellNestedMCFL L := chain_closed _ marked _
  have semi := WellNestedWordProblem.ParikhGrammar.semilinear_of_wellNested mc weight
  let size (g:G) := if h:∃t:H,i t=g then sz h.choose else 0
  have valueSize (t:H) : size (i t)=sz t := by
    have h : ∃s:H,i s=i t := ⟨t,rfl⟩
    simp [size,h,inj h.choose_spec]
  have fibres : WellNestedWordProblem.LinearFibers.BoundedFibers ((MCFG.value weight) '' L) := by
    intro n
    let measure (v:Fin n→A) := size ((((List.ofFn v).map e).prod)⁻¹)
    refine ⟨Finset.univ.sup measure,?_⟩
    rintro _ ⟨w,⟨hw,chain⟩,rfl⟩ len
    obtain ⟨u,v,rfl,good⟩ := decode R w chain
    rw [sizes] at len ⊢
    change read (Sum.elim _ e) (pair u v)=1 at hw
    rw [meaning] at hw
    have eq := eq_inv_of_mul_eq_one_left hw
    change v.length=n at len
    subst n
    have cap := Finset.le_sup (f:=measure) (Finset.mem_univ (fun j:Fin v.length=>v[j.val]))
    simp only [measure,List.ofFn_getElem] at cap
    rw [←eq,valueSize] at cap
    exact (proper u good).trans cap
  obtain ⟨K,all⟩ := WellNestedWordProblem.LinearFibers.bound semi fibres
  refine ⟨K,fun u v good unit=>all (v.length,u.length) ⟨pair u v,⟨?_,(chain_pair R u v).mpr good⟩,sizes u v⟩⟩
  exact (meaning b i u v).trans unit

end WellNestedWordProblem.GeodesicPairs
#print axioms WellNestedWordProblem.GeodesicPairs.bounded_paths

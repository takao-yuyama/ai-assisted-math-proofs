import WellNestedWordProblem.MalnormalSpecialQuotients.PreparedCarrierFamily

/-! Protect one convex core while imposing its short-move tests
and connected contacts with each member of a finite family. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
open scoped Pointwise
noncomputable section

variable {G W I : Type} [Group G] [MulAction G W] {D : Distance W}

theorem exact_based_intersection_of_transport_factors
    (P Q K : Subgroup G) (A B : Set W) (keep : P≤K)
    (stableA : ∀ p∈P, p • A=A) (stableB : ∀ q∈Q, q • B=B)
    (factors : ∀ g∈K, (A∩g • B).Nonempty → g∈(P : Set G)*(Q : Set G)) :
    letI := MulAction.compHom W K.subtype
    let z := vertex (V := W) K
    z '' A∩z '' B=z '' (A∩B) := by
  let _ := MulAction.compHom W K.subtype
  let z := vertex (V := W) K
  change z '' A∩z '' B=z '' (A∩B)
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨a,ha,rfl⟩,b,hb,read⟩
    obtain ⟨k,moved⟩ := Quotient.exact read.symm
    change k.val • b=a at moved
    obtain ⟨p,hp,q,hq,eq⟩ := Set.mem_mul.mp
      (factors k.val k.property ⟨a,ha,b,hb,moved⟩)
    have inA : p⁻¹ • a∈A := stableA p⁻¹ (P.inv_mem hp) ▸ Set.smul_mem_smul_set ha
    have inB : q • b∈B := stableB q hq ▸ Set.smul_mem_smul_set hb
    have same : p⁻¹ • a=q • b := by rw [←moved,←eq,mul_smul,inv_smul_smul]
    exact ⟨p⁻¹ • a,⟨inA,same.symm ▸ inB⟩,vertex_smul (⟨p⁻¹,keep (P.inv_mem hp)⟩ : K) a⟩
  · rintro _ ⟨a,⟨ha,hb⟩,rfl⟩
    exact ⟨⟨a,ha,rfl⟩,a,hb,rfl⟩

theorem refine_cover_around_fixed_core [Finite I]
    (iso : ∀ (g : G) (x y : W), D.d (g • x) (g • y)=D.d x y)
    (proper : ∀ (x : W) (R : ℕ), {y | D.d y x≤R}.Finite)
    (free : ∀ (x : W) (g h : G), g • x=h • x → g=h)
    (C : Set W) (P : Subgroup G) (B : I→Set W) (Q : I→Subgroup G)
    (bankC : HasOrbitBank P C) (bankB : ∀ i, HasOrbitBank (Q i) (B i))
    (meet : ∀ i, (C∩B i).Nonempty) (selfSep : SubsetSeparable ((P : Set G)*(P : Set G)))
    (sep : ∀ i, SubsetSeparable ((P : Set G)*(Q i : Set G)))
    (R S : ℕ) (given : Subgroup G) [given.FiniteIndex] (retain : P≤given) :
    ∃ N : Subgroup G, N.FiniteIndex ∧ P≤N ∧ N≤given ∧
      (∀ g∈N, ∀ x∈C, ∀ y∈C, D.d x (g • y)≤R → g∈P) ∧
      (∀ i (g : G), g∈N → (Superconvex.neighborhood D C S∩g • B i).Nonempty → (C∩g • B i).Nonempty) ∧
      letI := MulAction.compHom W N.subtype
      let z := vertex (V := W) N
      ∀ i, z '' C∩z '' B i=z '' (C∩B i) := by
  classical
  obtain ⟨J,finite,u,read⟩ := bankC
  choose I' finite' v reads using bankB
  let _ : Finite J := finite
  let _ : ∀ i, Finite (I' i) := finite'
  obtain ⟨K,tests⟩ := saturated_cover_for_no_short_carrier_moves iso proper free P u R selfSep
  let H := given⊓saturation P K
  have pH : P≤H := le_inf retain (subgroup_le_saturation P K)
  obtain ⟨F,finiteF,a,far⟩ := finite_orbit_bank_for_thickening iso proper P u S
  let _ : Finite F := finiteF
  have thicker : orbitBank P a=Superconvex.neighborhood D C S := far.trans (congrArg (fun A => Superconvex.neighborhood D A S) read)
  obtain ⟨N,idx,keep,below,test⟩ := simultaneous_based_transport_factorizations (fun _ : I => F) I'
    free (fun _ => P) Q (fun _ => a) v sep P H pH (fun _ => le_rfl)
  have factors (i : I) (g : G) (hg : g∈N) (touch : (Superconvex.neighborhood D C S∩g • B i).Nonempty) :
      g∈(P : Set G)*(Q i : Set G) := test i g hg (by rwa [thicker,reads i])
  have fixedP (g : G) (hg : g∈P) : g • C=C := by
    rw [←read]
    apply Set.Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact orbit_bank_stable P u ⟨g,hg⟩ hx
    · intro x hx
      exact ⟨g⁻¹ • x,orbit_bank_stable P u ⟨g⁻¹,P.inv_mem hg⟩ hx,smul_inv_smul _ _⟩
  have fixedQ (i : I) (g : G) (hg : g∈Q i) : g • B i=B i := by
    rw [←reads i]
    apply Set.Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact orbit_bank_stable (Q i) (v i) ⟨g,hg⟩ hx
    · intro x hx
      exact ⟨g⁻¹ • x,orbit_bank_stable (Q i) (v i) ⟨g⁻¹,(Q i).inv_mem hg⟩ hx,smul_inv_smul _ _⟩
  refine ⟨N,idx,keep,below.trans inf_le_left,?_,?_,?_⟩
  · intro g hg x hx y hy h
    exact tests g (below hg).2 x (read.symm ▸ hx) y (read.symm ▸ hy) h
  · intro i g hg touch
    obtain ⟨p,hp,q,hq,eq⟩ := Set.mem_mul.mp (factors i g hg touch)
    obtain ⟨b,hC,hB⟩ := meet i
    refine ⟨p • b, fixedP p hp ▸ Set.smul_mem_smul_set hC,
      q⁻¹ • b,fixedQ i q⁻¹ ((Q i).inv_mem hq) ▸ Set.smul_mem_smul_set hB,?_⟩
    change g • (q⁻¹ • b)=p • b
    rw [←eq,mul_smul,smul_inv_smul]
  · let _ := MulAction.compHom W N.subtype
    change ∀ i, vertex (V := W) N '' C∩vertex (V := W) N '' B i=vertex (V := W) N '' (C∩B i)
    intro i
    exact exact_based_intersection_of_transport_factors P (Q i) N C (B i) keep fixedP (fixedQ i)
      (fun g hg touch => factors i g hg (touch.mono (fun x hx =>
        ⟨⟨x,hx.1,(D.refl _).le.trans (Nat.zero_le _)⟩,hx.2⟩)))

end
end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.refine_cover_around_fixed_core

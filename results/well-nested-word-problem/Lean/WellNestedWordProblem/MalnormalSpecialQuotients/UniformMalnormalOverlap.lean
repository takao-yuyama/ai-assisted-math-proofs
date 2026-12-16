import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteFamilyOrbitBanks
import WellNestedWordProblem.MalnormalSpecialQuotients.ShortcutCorners
import WellNestedWordProblem.MalnormalSpecialQuotients.ProperOrbitBankIntersections

/-! Finite orbit banks and malnormality bound overlaps between
two different carrier families in a proper developed metric. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex
open scoped Pointwise
noncomputable section

variable {G W I : Type} [Group G] [MulAction G W] {D : Distance W}

theorem translate_orbit_bank (P : Subgroup G) (u : I→W) (g : G) :
    orbitBank (P.map (MulAut.conj g).toMonoidHom) (fun i => g • u i)=g • orbitBank P u := by
  ext x
  constructor
  · rintro ⟨i,k,rfl⟩
    obtain ⟨h,hh,read⟩ := k.property
    refine ⟨h • u i,⟨i,⟨h,hh⟩,rfl⟩,?_⟩
    have hK : g*h*g⁻¹=k.val := read
    change g • (h • u i)=k.val • (g • u i)
    rw [←hK,←mul_smul,←mul_smul,inv_mul_cancel_right]
  · rintro ⟨_,⟨i,h,rfl⟩,rfl⟩
    refine ⟨i,⟨g*h.val*g⁻¹,⟨h.val,h.property,rfl⟩⟩,?_⟩
    change (g*h.val*g⁻¹) • (g • u i)=g • (h.val • u i)
    rw [←mul_smul,←mul_smul,inv_mul_cancel_right]

private theorem orbit_bank_fixed (P : Subgroup G) (u : I→W) (g : P) :
    g.val • orbitBank P u=orbitBank P u := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact orbit_bank_stable P u g hx
  · intro x hx
    exact ⟨g.val⁻¹ • x,orbit_bank_stable P u g⁻¹ hx,smul_inv_smul _ _⟩

private theorem finite_pair_intersection_of_finite_stabilizer {J : Type} [Finite I] [Finite J]
    (transporters : ∀ a b : W, Finite {g : G // g • a=b})
    (P Q : Subgroup G) (u : I→W) (v : J→W) (g : G)
    (finite : Finite (P⊓Q.map (MulAut.conj g).toMonoidHom : Subgroup G)) :
    (orbitBank P u∩g • orbitBank Q v).Finite := by
  let H := Q.map (MulAut.conj g).toMonoidHom
  have right : HasOrbitBank H (g • orbitBank Q v) :=
    ⟨J,inferInstance,(fun j=>g • v j),translate_orbit_bank Q v g⟩
  obtain ⟨J',fJ',w,asBank⟩ := intersect_orbit_banks_of_finite_transporters transporters
    (show HasOrbitBank P (orbitBank P u) from ⟨I,inferInstance,u,rfl⟩) right
  let _ : Finite J' := fJ'
  let _ := finite
  rw [←asBank]
  apply (Set.finite_range (fun z : J' × (P⊓H : Subgroup G) => z.2.val • w z.1)).subset
  rintro _ ⟨j,h,rfl⟩
  exact ⟨⟨j,h⟩,rfl⟩

private theorem neighbourhood_deck_translate
    (iso : ∀ (g : G) (x y : W), D.d (g • x) (g • y)=D.d x y)
    (A : Set W) (g : G) (r : ℕ) :
    Superconvex.neighborhood D (g • A) r=g • Superconvex.neighborhood D A r := by
  ext x
  constructor
  · rintro ⟨_,⟨y,hy,rfl⟩,close⟩
    refine ⟨g⁻¹ • x,⟨y,hy,?_⟩,smul_inv_smul _ _⟩
    have read := iso g (g⁻¹ • x) y
    rw [smul_inv_smul] at read
    exact read ▸ close
  · rintro ⟨_,⟨y,hy,close⟩,rfl⟩
    exact ⟨g • y,Set.smul_mem_smul_set hy,(iso g _ _).trans_le close⟩

theorem uniform_neighborhood_overlap_of_carrier_banks
    (iso : ∀ (g : G) (x y : W), D.d (g • x) (g • y)=D.d x y)
    (proper : ∀ (x : W) (r : ℕ), {y | D.d y x≤r}.Finite)
    (transporters : ∀ a b : W, Finite {g : G // g • a=b})
    (P Q : Subgroup G) (A B : Set W) (bankA : HasOrbitBank P A) (bankB : HasOrbitBank Q B) (r : ℕ)
    (good : G→Prop)
    (stable : ∀ g, good g → ∀ p∈P, ∀ q∈Q, good (p*g*q))
    (finite : ∀ g, good g → Finite (P⊓Q.map (MulAut.conj g).toMonoidHom : Subgroup G)) :
    ∃ M : ℕ, ∀ g, good g → OverlapBound D A (g • B) r M := by
  classical
  obtain ⟨I,fI,u,readA⟩ := bankA
  obtain ⟨J,fJ,v,readB⟩ := bankB
  let _ : Finite I := fI
  let _ : Finite J := fJ
  obtain ⟨I',fI',u',thickA⟩ := finite_orbit_bank_for_thickening iso proper P u r
  obtain ⟨J',fJ',v',thickB⟩ := finite_orbit_bank_for_thickening iso proper Q v r
  let _ : Finite I' := fI'
  let _ : Finite J' := fJ'
  let U := orbitBank P u'
  let V' := orbitBank Q v'
  have uEq : U=Superconvex.neighborhood D A r := thickA.trans (congrArg (fun s => Superconvex.neighborhood D s r) readA)
  have vEq : V'=Superconvex.neighborhood D B r := thickB.trans (congrArg (fun s => Superconvex.neighborhood D s r) readB)
  let T := {t : G // good t ∧ ∃ (i : I') (j : J'), t • v' j=u' i}
  have choose_ (t : T) : ∃ (i : I') (j : J'), t.val • v' j=u' i := t.property.2
  choose left right move using choose_
  let _ (j : J') (i : I') : Finite {g : G // g • v' j=u' i} := transporters (v' j) (u' i)
  let rep (t : T) : Σ j : J', Σ i : I', {g : G // g • v' j=u' i} :=
    ⟨right t,left t,t.val,move t⟩
  let _ : Finite T := Finite.of_injective rep (fun _ _ eq =>
    Subtype.ext (congrArg (fun z : Σ j : J', Σ i : I', {g : G // g • v' j=u' i} => z.2.2.val) eq))
  let _ : Fintype T := Fintype.ofFinite T
  let S (t : T) := U∩t.val • V'
  have local_ (t : T) : ∃ M : ℕ, ∀ x∈S t, ∀ y∈S t, D.d x y≤M := by
    let _ : Finite (S t) :=
      (finite_pair_intersection_of_finite_stabilizer transporters P Q u' v' t.val (finite t.val t.property.1)).to_subtype
    have bounded := (Set.finite_range (fun z : S t × S t => D.d z.1.val z.2.val)).bddAbove
    obtain ⟨M,bound⟩ := bounded
    exact ⟨M,fun x hx y hy => bound ⟨(⟨x,hx⟩,⟨y,hy⟩),rfl⟩⟩
  choose M tests using local_
  refine ⟨(Finset.univ : Finset T).sup M,?_⟩
  intro g hg x hx y hy
  rw [←uEq,neighbourhood_deck_translate iso,←vEq] at hx hy
  obtain ⟨i,p,readX⟩ := hx.1
  obtain ⟨_,⟨j,q,rfl⟩,readY⟩ := hx.2
  change g • (q.val • v' j)=x at readY
  let s := p.val⁻¹*g*q.val
  have hS : s • v' j=u' i := by
    change (p.val⁻¹*g*q.val) • v' j=u' i
    rw [mul_smul,mul_smul,readY,←readX,inv_smul_smul]
  let t : T := ⟨s,stable g hg p.val⁻¹ (P.inv_mem p.property) q.val q.property,i,j,hS⟩
  have trans : s • V'=p.val⁻¹ • (g • V') := by
    dsimp only [s,V']
    rw [mul_smul,mul_smul,orbit_bank_fixed Q v' q]
  have position (a : W) (ha : a∈U∩g • V') : p.val⁻¹ • a∈S t := by
    refine ⟨orbit_bank_stable P u' p⁻¹ ha.1,?_⟩
    change p.val⁻¹ • a∈s • V'
    rw [trans]
    exact Set.smul_mem_smul_set ha.2
  have dist := tests t _ (position x hx) _ (position y hy)
  rw [iso] at dist
  exact dist.trans (Finset.le_sup (f := M) (Finset.mem_univ t))

theorem uniform_neighborhood_overlap_of_finite_pair_banks
    (iso : ∀ (g : G) (x y : W), D.d (g • x) (g • y)=D.d x y)
    (proper : ∀ (x : W) (r : ℕ), {y | D.d y x≤r}.Finite)
    (free : ∀ (x : W) (g h : G), g • x=h • x → g=h)
    (P Q : Subgroup G) (A B : Set W) (bankA : HasOrbitBank P A) (bankB : HasOrbitBank Q B) (r : ℕ)
    (good : G→Prop)
    (stable : ∀ g, good g → ∀ p∈P, ∀ q∈Q, good (p*g*q))
    (finite : ∀ g, good g → Finite (P⊓Q.map (MulAut.conj g).toMonoidHom : Subgroup G)) :
    ∃ M : ℕ, ∀ g, good g → OverlapBound D A (g • B) r M := by
  apply uniform_neighborhood_overlap_of_carrier_banks iso proper ?_ P Q A B bankA bankB r good stable finite
  intro a b
  have _ : Subsingleton {g : G // g • a=b} :=
    ⟨fun g h => Subtype.ext (free a g.val h.val (g.property.trans h.property.symm))⟩
  infer_instance

theorem uniform_neighborhood_overlap_of_malnormal_pair_banks
    (iso : ∀ (g : G) (x y : W), D.d (g • x) (g • y)=D.d x y)
    (proper : ∀ (x : W) (r : ℕ), {y | D.d y x≤r}.Finite)
    (free : ∀ (x : W) (g h : G), g • x=h • x → g=h)
    (P Q : Subgroup G) (A B : Set W) (bankA : HasOrbitBank P A) (bankB : HasOrbitBank Q B) (r : ℕ)
    (good : G→Prop)
    (stable : ∀ g, good g → ∀ p∈P, ∀ q∈Q, good (p*g*q))
    (mal : ∀ g, good g → P⊓Q.map (MulAut.conj g).toMonoidHom=⊥) :
    ∃ M : ℕ, ∀ g, good g → OverlapBound D A (g • B) r M := by
  apply uniform_neighborhood_overlap_of_finite_pair_banks iso proper free P Q A B bankA bankB r good stable
  intro g hg
  rw [mal g hg]
  infer_instance

theorem uniform_neighborhood_overlap_of_almost_malnormal_bank
    (iso : ∀ (g : G) (x y : W), D.d (g • x) (g • y)=D.d x y)
    (proper : ∀ (x : W) (r : ℕ), {y | D.d y x≤r}.Finite)
    (free : ∀ (x : W) (g h : G), g • x=h • x → g=h)
    (P : Subgroup G) (A : Set W) (bank : HasOrbitBank P A) (r : ℕ)
    (almost : ∀ g∉P, Finite (P⊓P.map (MulAut.conj g).toMonoidHom : Subgroup G)) :
    ∃ M : ℕ, ∀ g∉P, OverlapBound D A (g • A) r M := by
  apply uniform_neighborhood_overlap_of_finite_pair_banks iso proper free P P A A bank bank r (·∉P) ?_ almost
  intro g outside p hp q hq mem
  apply outside
  have back := P.mul_mem (P.mul_mem (P.inv_mem hp) mem) (P.inv_mem hq)
  suffices p⁻¹*(p*g*q)*q⁻¹=g from this ▸ back
  group

theorem uniform_neighborhood_overlap_of_malnormal_bank
    (iso : ∀ (g : G) (x y : W), D.d (g • x) (g • y)=D.d x y)
    (proper : ∀ (x : W) (r : ℕ), {y | D.d y x≤r}.Finite)
    (free : ∀ (x : W) (g h : G), g • x=h • x → g=h)
    (P : Subgroup G) (A : Set W) (bank : HasOrbitBank P A) (r : ℕ)
    (mal : ∀ g∉P, P⊓P.map (MulAut.conj g).toMonoidHom=⊥) :
    ∃ M : ℕ, ∀ g∉P, OverlapBound D A (g • A) r M := by
  apply uniform_neighborhood_overlap_of_malnormal_pair_banks iso proper free P P A A bank bank r (·∉P) ?_ mal
  intro g outside p hp q hq mem
  apply outside
  have back := P.mul_mem (P.mul_mem (P.inv_mem hp) mem) (P.inv_mem hq)
  suffices p⁻¹*(p*g*q)*q⁻¹=g from this ▸ back
  group

end
end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.uniform_neighborhood_overlap_of_malnormal_pair_banks
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.uniform_neighborhood_overlap_of_malnormal_bank
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.uniform_neighborhood_overlap_of_almost_malnormal_bank

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.uniform_neighborhood_overlap_of_carrier_banks

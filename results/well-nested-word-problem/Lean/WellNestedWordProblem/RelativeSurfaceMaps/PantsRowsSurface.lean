import WellNestedWordProblem.RelativeSurfaceMaps.PantsModel
import WNGraphPairCutDichotomy

/-! Recognize the pants certificate from the Whitehead argument as
an actual orientable surface model. Relative free indecomposability
ensures that all three topological boundaries occur in the marking. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.Relative.Pants

open Monoid WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph WellNestedWordProblem.SurfaceGraph.Polygon

private noncomputable def intGenerator {A : Type} [Group A] (u : A) (live : ¬ IsOfFinOrder u)
    (spans : Subgroup.zpowers u = ⊤) : Multiplicative ℤ ≃* A :=
  MulEquiv.ofBijective (zpowersHom A u)
    ⟨fun a b h => congrArg Multiplicative.ofAdd (injective_zpow_iff_not_isOfFinOrder.mpr live h),
     fun x => by
      have hx : x ∈ Subgroup.zpowers u := spans ▸ (show x ∈ (⊤ : Subgroup A) from Subgroup.mem_top x)
      obtain ⟨n,hn⟩ := hx
      exact ⟨Multiplicative.ofAdd n,hn⟩⟩

private theorem intGenerator_one {A : Type} [Group A] (u : A) (live : ¬ IsOfFinOrder u)
    (spans : Subgroup.zpowers u = ⊤) : intGenerator u live spans (Multiplicative.ofAdd 1) = u := by
  change u ^ (1 : ℤ) = u
  rw [zpow_one]

private theorem unique_generator {A : Type} [Unique A] (a : A) :
    FreeGroup.mulEquivIntOfUnique (FreeGroup.of a) = Multiplicative.ofAdd 1 := by
  simp [FreeGroup.mulEquivIntOfUnique,FreeGroup.equivIntOfUnique]

private theorem factor_live {A E : Type} [Group A] (f : A →* FreeGroup E) (inj : Function.Injective f) {u : A}
    (live : u ≠ 1) : ¬ IsOfFinOrder u := by
  intro finite
  obtain ⟨n,pos,killed⟩ := isOfFinOrder_iff_pow_eq_one.mp finite
  have eq : f u = 1 := (isOfFinOrder_iff_eq_one _).mp
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨n,pos,by rw [← map_pow,killed,map_one]⟩)
  exact live (inj (eq.trans f.map_one.symm))

private abbrev L := Side (id : Bool → Bool) true
private abbrev R := Side (id : Bool → Bool) false
private def genL : L := ⟨true,rfl⟩
private def genR : R := ⟨false,rfl⟩
private instance : Unique L := ⟨⟨genL⟩,fun x => Subtype.ext x.property⟩
private instance : Unique R := ⟨⟨genR⟩,fun x => Subtype.ext x.property⟩

private def splitBasis : K ≃* Coprod (FreeGroup L) (FreeGroup R) := WellNestedWordProblem.GraphPair.Whitehead.decomposition id

private theorem left_read : splitBasis (rim 0) = Coprod.inl (FreeGroup.of genL) := by
  change (WellNestedWordProblem.GraphPair.Whitehead.decomposition (id : Bool → Bool)) (FreeGroup.of true) = Coprod.inl (FreeGroup.of genL)
  simp [WellNestedWordProblem.GraphPair.Whitehead.decomposition,separate,genL]

private theorem right_read : splitBasis (rim 1) = Coprod.inr (FreeGroup.of genR) := by
  change (WellNestedWordProblem.GraphPair.Whitehead.decomposition (id : Bool → Bool)) (FreeGroup.of false) = Coprod.inr (FreeGroup.of genR)
  simp [WellNestedWordProblem.GraphPair.Whitehead.decomposition,separate,genR]

private theorem canonical_coordinates {A B : Type} [Group A] [Group B] {u : A} {v : B}
    (liveA : ¬ IsOfFinOrder u) (liveB : ¬ IsOfFinOrder v)
    (spansA : Subgroup.zpowers u = ⊤) (spansB : Subgroup.zpowers v = ⊤) :
    ∃ e : K ≃* Coprod A B, e (rim 0) = Coprod.inl u ∧ e (rim 1) = Coprod.inr v := by
  let a := (FreeGroup.mulEquivIntOfUnique (α := L)).trans (intGenerator u liveA spansA)
  let b := (FreeGroup.mulEquivIntOfUnique (α := R)).trans (intGenerator v liveB spansB)
  refine ⟨splitBasis.trans (a.coprodCongr b),?_,?_⟩
  · simp [left_read,a,unique_generator,intGenerator_one]
  · simp [right_read,b,unique_generator,intGenerator_one]

private theorem labels_in_coordinates {J E : Type} (w : Multiword J E) (h : PantsRows w) :
    ∃ e : FreeGroup E ≃* K, ∀ j, ∃ (p : Fin 3) (n : ℤ) (k : K),
      k⁻¹ * e (eval (w j)) * k = rim p ^ n := by
  obtain ⟨A,B,ga,gb,u,v,nu,nv,spansA,spansB,e,rows⟩ := h
  let _ := ga
  let _ := gb
  let f : A →* FreeGroup E := e.symm.toMonoidHom.comp Coprod.inl
  let g : B →* FreeGroup E := e.symm.toMonoidHom.comp Coprod.inr
  have liveA := factor_live f (e.symm.injective.comp Coprod.inl_injective) nu
  have liveB := factor_live g (e.symm.injective.comp Coprod.inr_injective) nv
  obtain ⟨p,left,right⟩ := canonical_coordinates liveA liveB spansA spansB
  refine ⟨e.trans p.symm,fun j => ?_⟩
  obtain ⟨k,here⟩ := rows j
  have row : p ((p.symm k)⁻¹ * (e.trans p.symm) (eval (w j)) * p.symm k) =
      k⁻¹ * e (eval (w j)) * k := by simp
  rcases here with ⟨a,eq⟩ | ⟨b,eq⟩ | mixed
  · have inCyclic : a ∈ Subgroup.zpowers u := spansA ▸ Subgroup.mem_top a
    obtain ⟨n,read⟩ := inCyclic
    refine ⟨0,n,p.symm k,p.injective ?_⟩
    change u ^ n = a at read
    rw [row,map_zpow,left,← map_zpow,read,eq]
  · have inCyclic : b ∈ Subgroup.zpowers v := spansB ▸ Subgroup.mem_top b
    obtain ⟨n,read⟩ := inCyclic
    refine ⟨1,n,p.symm k,p.injective ?_⟩
    change v ^ n = b at read
    rw [row,map_zpow,right,← map_zpow,read,eq]
  · refine ⟨2,-1,p.symm k,p.injective ?_⟩
    have third : p (rim 2) = (Coprod.inl u * Coprod.inr v)⁻¹ := by
      change p ((rim 0 * rim 1)⁻¹) = _
      rw [map_inv,map_mul,left,right]
    rw [row,map_zpow,third,zpow_neg_one,inv_inv,mixed]

private theorem ports_onto {I E : Type} (w : Multiword I E) (unsplit : ¬ HasFreeSplitting w)
    (e : FreeGroup E ≃* K) (port : I → Fin 3) (n : I → ℤ) (k : I → K)
    (reads : ∀ j, (k j)⁻¹ * e (eval (w j)) * k j = rim (port j) ^ n j) :
    Function.Surjective port := by
  intro missing
  by_contra! absent
  apply unsplit
  obtain ⟨r,arrives⟩ := send_remaining_to_generators missing
  let f := r.trans splitBasis
  refine ⟨FreeGroup L,FreeGroup R,inferInstance,inferInstance,inferInstance,inferInstance,
    e.trans f,fun j => ?_⟩
  refine ⟨f (k j),?_⟩
  have moved : (f (k j))⁻¹ * (e.trans f) (eval (w j)) * f (k j) =
      (f (rim (port j))) ^ n j := by
    simpa only [map_mul,map_inv,map_zpow,MulEquiv.trans_apply] using congrArg f (reads j)
  rw [moved]
  rcases arrives (port j) (absent j) with left | right
  · apply Or.inl
    change splitBasis (r (rim (port j))) ^ n j ∈ Coprod.inl.range
    rw [left,left_read,← map_zpow]
    exact ⟨_,rfl⟩
  · apply Or.inr
    change splitBasis (r (rim (port j))) ^ n j ∈ Coprod.inr.range
    rw [right,right_read,← map_zpow]
    exact ⟨_,rfl⟩

private theorem power_with_sign {G : Type} [Group G] {a b k : G} (n : ℤ)
    (eq : k⁻¹ * b * k = a ^ n) :
    ∃ s : Bool, a ^ n.natAbs = k⁻¹ * signed s b * k := by
  cases n with
  | ofNat n => exact ⟨true,by simpa [signed] using eq.symm⟩
  | negSucc n =>
    refine ⟨false,?_⟩
    have inv := congrArg (fun v : G => v⁻¹) eq.symm
    simpa [signed,zpow_negSucc,mul_inv_rev,mul_assoc] using inv

open WellNestedWordProblem.SurfaceGraph.Seam in
/-- A freely indecomposable pants certificate gives a surface model
whose boundary powers account for every marking. -/
theorem powered_model {I E : Type} (w : Multiword I E) (live : ∀ j, eval (w j) ≠ 1)
    (unsplit : ¬ HasFreeSplitting w) (h : PantsRows w) :
    PoweredSurfaceModel (fun j => eval (w j)) := by
  classical
  obtain ⟨e,h⟩ := labels_in_coordinates w h
  choose port n k reads using h
  let M := model.transportGroup e.symm
  have rim_eq (i : Fin 3) : M.generators.boundary i = e.symm (rim i) := by
    rw [Model.transport_boundary,model_boundary]
  have exec (j : I) :
      (e.symm (k j))⁻¹ * eval (w j) * e.symm (k j) = (e.symm (rim (port j))) ^ n j := by
    simpa only [map_mul,map_inv,map_zpow,MulEquiv.symm_apply_apply] using congrArg e.symm (reads j)
  have pos (j : I) : 0 < (n j).natAbs := by
    apply Int.natAbs_pos.mpr
    intro zero
    have read := exec j
    rw [zero,zpow_zero] at read
    exact live j (by
      have key := congrArg (fun x : FreeGroup E => e.symm (k j) * x * (e.symm (k j))⁻¹) read
      simpa [mul_assoc] using key)
  choose sign word using fun j => power_with_sign (n j) (exec j)
  refine .orientable 0 2 M {
    port := port
    onto := ports_onto w unsplit e port n k reads
    degree := fun j => (n j).natAbs
    positive := pos
    sign := sign
    turn := fun j => (e.symm (k j))⁻¹
    reads j := ?_ }
  change (M.generators.boundary (port j)) ^ (n j).natAbs =
    (e.symm (k j))⁻¹ * signed (sign j) (eval (w j)) * ((e.symm (k j))⁻¹)⁻¹
  rw [rim_eq,inv_inv]
  exact word j

end WellNestedWordProblem.RelativeSurfaceMaps.Relative.Pants

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.Relative.Pants.powered_model

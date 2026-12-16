import WellNestedWordProblem.MalnormalSpecialQuotients.IntrinsicCompletionKernel
import WellNestedWordProblem.MalnormalSpecialQuotients.SignedArtinEquiv

/-! The completion of a directed partial bijection reverses
when the direction reverses. Thus the canonical completion
and its return-label kernel respect signed changes of charts. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

open Function Relation WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
noncomputable section

variable {U : Type} {R : U → U → Prop}

private theorem steps_cons {x y z : U} {n : ℕ} (edge : R x y) (p : Steps R y n z) :
    Steps R x (n+1) z := by
  induction p with
  | nil => exact Steps.nil.snoc edge
  | snoc _ step ih => exact ih.snoc step

private theorem reverse_steps {x y : U} {n : ℕ} (p : Steps R x n y) :
    Steps (swap R) y n x := by
  induction p with
  | nil => exact .nil
  | snoc _ step ih => exact steps_cons (R := swap R) step ih

theorem reverse_path_length (x y : U) : length (swap R) x y = length R y x := by
  apply congrArg sInf
  ext n
  exact ⟨reverse_steps (R:=swap R),reverse_steps (R:=R)⟩

variable [Finite U]

theorem rotation_of_reversed_edges (bij : PartialBijection R) (v : U) :
    rotation bij.reverse v = (rotation bij).symm v := by
  have edge := completed_reverse (rotated bij ((rotation bij).symm v))
  rw [Equiv.apply_symm_apply] at edge
  exact rotation_eq bij.reverse edge

theorem displacement_of_reversed_edges (bij : PartialBijection R) (v : U) :
    displacement bij.reverse v = displacement bij ((rotation bij).symm v) := by
  classical
  let prev := (rotation bij).symm v
  have row (g : U) (edge : R g v) : g=prev := by
    apply (rotation bij).injective
    rw [Equiv.apply_symm_apply]
    exact rotation_eq bij (.inl edge)
  have eq : (∃ g, R g v) ↔ ∃ w,R prev w := by
    constructor
    · rintro ⟨g,hg⟩
      exact ⟨v,row g hg ▸ hg⟩
    · rintro ⟨w,hw⟩
      have read : rotation bij prev=w := rotation_eq bij (.inl hw)
      change rotation bij ((rotation bij).symm v)=w at read
      rw [Equiv.apply_symm_apply] at read
      exact ⟨prev,read.symm ▸ hw⟩
  unfold displacement
  change (if ∃ g,R g v then (1:Int) else -(length (swap R) (rotation bij.reverse v) v : Int))=_
  rw [eq,rotation_of_reversed_edges,reverse_path_length]
  change _=(if ∃ w,R prev w then (1:Int) else -(length R (rotation bij prev) prev : Int))
  rw [show rotation bij prev=v from (rotation bij).apply_symm_apply v]

section Chart

variable {L M V : Type} [Finite V] {E : L → L → Prop} {F : M → M → Prop}
variable (X : Local E U) (Y : Local F V) (b : L → M) (s : L → Bool)
variable (comm : ∀ l k,E l k → F (b l) (b k)) (f : U ≃ V)

def chartEdge (Y : Local F V) (a : M) (positive : Bool) (x y : V) : Prop :=
  if positive then Y.edge a x y else Y.edge a y x

variable (edges : ∀ l x y, X.edge l x y ↔ chartEdge Y (b l) (s l) (f x) (f y))

include edges in
theorem completed_travel_signed_chart (w : Artin E) (x : U × Artin E) :
    (f (travel X w x).1,signedArtinMap b s comm (travel X w x).2) =
      travel Y (signedArtinMap b s comm w) (f x.1,signedArtinMap b s comm x.2) := by
  let ψ := signedArtinMap b s comm
  let chart (x : U × Artin E) : V × Artin F := (f x.1,ψ x.2)
  have plus (a : L) (p : U × Artin E) :
      chart (travel X (gen E a) p)=travel Y (ψ (gen E a)) (chart p) := by
    have read : ψ (gen E a)=letter F (b a,s a) := signed_artin_map_gen ..
    cases hs : s a
    · have step (x y : U) : X.edge a x y ↔ (swap (Y.edge (b a))) (f x) (f y) := by
        simpa only [chartEdge,hs,Bool.false_eq_true,ite_false] using edges a x y
      have move := rotation_map_equiv f step (X.injective_edges a) (Y.injective_edges (b a)).reverse p.1
      rw [rotation_of_reversed_edges (Y.injective_edges (b a)) (f p.1)] at move
      have displacement := displacement_map_equiv f step (X.injective_edges a) (Y.injective_edges (b a)).reverse p.1
      rw [displacement_of_reversed_edges (Y.injective_edges (b a)) (f p.1)] at displacement
      rw [hs] at read
      rw [read,travel_gen,show letter F (b a,false)=(gen F (b a))⁻¹ from rfl,travel_inv_gen]
      apply Prod.ext
      · exact move
      · change ψ (p.2*stepWeight X a p.1)=ψ p.2*(stepWeight Y (b a) ((rotation (Y.injective_edges (b a))).symm (f p.1)))⁻¹
        rw [map_mul,stepWeight,stepWeight,map_zpow,read,show letter F (b a,false)=(gen F (b a))⁻¹ from rfl,
          ←displacement,inv_zpow]
    · have step (x y : U) : X.edge a x y ↔ Y.edge (b a) (f x) (f y) := by
        simpa only [chartEdge,hs,ite_true] using edges a x y
      have move := rotation_map_equiv f step (X.injective_edges a) (Y.injective_edges (b a)) p.1
      have displacement := displacement_map_equiv f step (X.injective_edges a) (Y.injective_edges (b a)) p.1
      rw [hs] at read
      rw [read,travel_gen,show letter F (b a,true)=gen F (b a) from rfl,travel_gen]
      apply Prod.ext
      · exact move
      · change ψ (p.2*stepWeight X a p.1)=ψ p.2*stepWeight Y (b a) (f p.1)
        rw [map_mul,stepWeight,stepWeight,map_zpow,read,show letter F (b a,true)=gen F (b a) from rfl,displacement]
  have minus (a : L) (p : U × Artin E) :
      chart (travel X (gen E a)⁻¹ p)=travel Y ((ψ (gen E a))⁻¹) (chart p) := by
    have read := plus a (travel X (gen E a)⁻¹ p)
    rw [←travel_mul,inv_mul_cancel,travel_one] at read
    have cancel : ψ (gen E a) * (ψ (gen E a))⁻¹=1 := mul_inv_cancel _
    calc
      chart (travel X (gen E a)⁻¹ p) =
          travel Y 1 (chart (travel X (gen E a)⁻¹ p)) := (travel_one Y _).symm
      _ = travel Y (ψ (gen E a) * (ψ (gen E a))⁻¹) (chart (travel X (gen E a)⁻¹ p)) :=
        congrArg (fun g : Artin F=>travel Y g (chart (travel X (gen E a)⁻¹ p))) cancel.symm
      _ = travel Y ((ψ (gen E a))⁻¹) (travel Y (ψ (gen E a)) (chart (travel X (gen E a)⁻¹ p))) :=
        travel_mul Y _ _ _
      _ = _ := congrArg (travel Y ((ψ (gen E a))⁻¹)) read.symm
  have mem : w∈Subgroup.closure (Set.range (gen E)) := by
    rw [show Subgroup.closure (Set.range (gen E))=⊤ from PresentedGroup.closure_range_of _]
    trivial
  change chart (travel X w x)=travel Y (ψ w) (chart x)
  induction mem using Subgroup.closure_induction_right generalizing x with
  | one => simp only [travel_one,map_one]
  | mul_right _ _ _ h ih =>
    obtain ⟨a,rfl⟩ := h
    rw [travel_mul,map_mul,travel_mul,←ih,plus]
  | mul_inv_cancel _ _ _ h ih =>
    obtain ⟨a,rfl⟩ := h
    rw [travel_mul,map_mul,map_inv,travel_mul,←ih,minus]

include edges in
theorem finite_completion_kernel_signed_chart {Q : Type} [Group Q] (π : Artin F →* Q) :
    (finiteLiftedHom Y π).ker.comap (signedArtinMap b s comm) =
      (finiteLiftedHom X (π.comp (signedArtinMap b s comm))).ker := by
  ext w
  change signedArtinMap b s comm w∈(finiteLiftedHom Y π).ker ↔
    w∈(finiteLiftedHom X (π.comp (signedArtinMap b s comm))).ker
  rw [mem_finite_completion_kernel,mem_finite_completion_kernel]
  have test (x : U) :
      ((travel Y (signedArtinMap b s comm w) (f x,1)).1=f x ∧
        π (travel Y (signedArtinMap b s comm w) (f x,1)).2=1) ↔
      ((travel X w (x,1)).1=x ∧ (π.comp (signedArtinMap b s comm)) (travel X w (x,1)).2=1) := by
    have eq := completed_travel_signed_chart X Y b s comm f edges w (x,1)
    rw [show (signedArtinMap b s comm) ((x,1) : U×Artin E).2 = 1 from map_one _] at eq
    change _=travel Y (signedArtinMap b s comm w) (f x,1) at eq
    rw [←eq]
    exact and_congr f.injective.eq_iff Iff.rfl
  constructor
  · exact fun all x=>(test x).mp (all (f x))
  · intro all y
    obtain ⟨x,rfl⟩ := f.surjective y
    exact (test x).mpr (all x)

end Chart
end
end WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Canonical.finite_completion_kernel_signed_chart

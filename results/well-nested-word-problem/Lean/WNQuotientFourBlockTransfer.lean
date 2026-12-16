import WNNormalizerFourWords
import WNExchangeWord

/-! A common detector for all short hybrids. The ambient grammar may
recognize a product much longer than the tested ball. Every other row
already fixes the detector, so an accepted replacement tests precisely
the quotient value of the changed row. -/
namespace WellNestedWordProblem.Quotient.FourBlockTransfer
open WellNestedWordProblem.NormalizerReduction WellNestedWordProblem.FixedAction WellNestedWordProblem.Exchange.Word
variable {G T : Type} [Group G]

def stabilizer {F K : Type} [Group F] [Group K] (ρ : F→*MulAut K) (t : K) : Subgroup F where
  carrier := {g | ρ g t=t}
  one_mem' := by simp
  mul_mem' := by intro a b ha hb; change ρ (a*b) t=t; rw [map_mul,MulAut.mul_apply,hb,ha]
  inv_mem' := by
    intro a h
    have e := congrArg (ρ a⁻¹) h
    simpa [map_inv] using e.symm

theorem cancel_rows {F : Type} [Group F] (S : Subgroup F) (xs ys : List F) (x : F)
    (left : ∀g∈xs,g∈S) (right : ∀g∈ys,g∈S) :
    (xs++x::ys).prod∈S ↔ x∈S := by
  have l := S.list_prod_mem left
  have r := S.list_prod_mem right
  rw [List.prod_append,List.prod_cons]
  constructor
  · intro all
    have eq := S.mul_mem (S.mul_mem (S.inv_mem l) all) (S.inv_mem r)
    simpa [mul_assoc] using eq
  · intro mem; exact S.mul_mem l (S.mul_mem mem r)

noncomputable def short [Fintype T] (l : Nat) (F : Subgroup G) (a : T→F) : Finset F := by
  classical
  exact (Finset.univ : Finset (Fin l→T)).image (fun z => value a (List.ofFn z))

theorem short_mem [Fintype T] {l : Nat} (F : Subgroup G) (a : T→F) (w : List T) (hw : w.length=l) :
    value a w∈short l F a := by
  classical
  apply Finset.mem_image.mpr
  refine ⟨fun i => w[i.val]'(by rw [hw]; exact i.isLt),Finset.mem_univ _,?_⟩
  congr 1
  apply List.ext_getElem <;> simp [hw]

theorem tests [Fintype T] (F K : Subgroup G) (norm : F≤Subgroup.normalizer (K:Set G)) (apart : Disjoint F K)
    (a : T→F) (l : Nat) :
    ∃ t : K, let S := stabilizer (action F K norm) t
      let q := QuotientGroup.mk' (almost (action F K norm))
      (∀w : List T,w.length=l → (value a w∈S ↔ q (value a w)=1)) ∧
      (∀rows : List (List T),(∀w∈rows,w.length=l ∧ q (value a w)=1) →
        (∀v : F,(((rows.map (value a)).prod : F):G)*(t:G)*(v:G)*(t:G)⁻¹=1 ↔ (rows.map (value a)).prod*v=1)) ∧
      (∀xs ys : List (List T), ∀w : List T,w.length=l →
        (∀z∈xs,z.length=l ∧ q (value a z)=1) → (∀z∈ys,z.length=l ∧ q (value a z)=1) →
        ∀v : F,(((xs++w::ys).map (value a)).prod : F)*(t:G)*(v:G)*(t:G)⁻¹=1 → q (value a w)=1) := by
  classical
  let q := QuotientGroup.mk' (almost (action F K norm))
  obtain ⟨t,test⟩ := quotient_detector (action F K norm) (short l F a)
  let S := stabilizer (action F K norm) t
  have local_ (w : List T) (h : w.length=l) : value a w∈S ↔ q (value a w)=1 := test _ (short_mem F a w h)
  have inside (xs : List (List T)) (all : ∀w∈xs,w.length=l ∧ q (value a w)=1) :
      ∀g∈xs.map (value a),g∈S := by
    intro g mem; obtain ⟨w,hw,rfl⟩ := List.mem_map.mp mem
    exact (local_ w (all w hw).1).mpr (all w hw).2
  refine ⟨t,local_,?_,?_⟩
  · intro xs rows v
    rw [four_blocks F K norm apart]
    exact and_iff_left (S.list_prod_mem (inside xs rows))
  · intro xs ys w hw left right v accepted
    have member : ((xs++w::ys).map (value a)).prod∈S := ((four_blocks F K norm apart _ v t).mp accepted).2
    simp only [List.map_append,List.map_cons] at member
    exact (local_ w hw).mp ((cancel_rows S _ _ _ (inside xs left) (inside ys right)).mp member)

#print axioms tests
end WellNestedWordProblem.Quotient.FourBlockTransfer

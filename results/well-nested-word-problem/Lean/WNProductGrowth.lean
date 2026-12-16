import WNOneCut
import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-! Squaring of the size of a finite set under a bounded positive product,
up to a polynomial in the spelling length. -/
namespace WellNestedWordProblem.ProductGrowth
open WellNestedWordProblem.OneCut WellNestedWordProblem.Exchange.Word WellNestedWordProblem.Exchange.Cells WellNestedWordProblem.Exchange.Commuting
open scoped Pointwise
variable {K U T G : Type} [Group G]

private theorem bind_value (e : T→G) (l : List K) (f : K→List T) :
    value e (l.flatMap f)=(l.map (fun j => value e (f j))).prod := by
  induction l with | nil => rfl | cons j js ih => simp [ih]

private theorem marked_value (e : T→G) (mark : T) (hm : e mark=1) (l : List K) (f : K→List T) :
    value e ((l.flatMap (fun j => markCell mark (f j))).map Prod.fst)=value e (l.flatMap f) := by
  induction l with
  | nil => rfl
  | cons j js ih =>
    simp only [List.flatMap_cons,List.map_append,value_append,ih]
    congr 1
    simp [markCell,value,List.map_map,Function.comp_def,hm]

private theorem same_length (l : List K) (f : K→List T) (d : Nat) (h : ∀j∈l,(f j).length=d) :
    (l.flatMap f).length=l.length*d := by
  induction l with
  | nil => simp
  | cons j js ih => simp [h j (by simp), ih (fun t ht => h t (by simp [ht])),Nat.succ_mul,Nat.add_comm]

private theorem product_mem [DecidableEq G] (X : Finset G) (l : List K) (v : K→G)
    (mem : ∀j∈l,v j∈X) : (l.map v).prod∈ X^l.length := by
  induction l with
  | nil => simp
  | cons j js ih =>
    simpa only [List.map_cons,List.prod_cons,List.length_cons,pow_succ'] using
      Finset.mul_mem_mul (mem j (by simp)) (ih (fun z hz => mem _ (by simp [hz])))

/-- Any finite set of group elements having length-d positive and inverse
spellings grows quadratically under a fixed-length product up to one
grammar polynomial. The exponent of the product is independent of X,d. -/
theorem product_bound [Finite T] [Nonempty T] [DecidableEq G] (e : T→G) (mark : T) (hm : e mark=1)
    (wn : WellNestedMCFG.IsWellNestedMCFL {w | value e w=1}) :
    ∃ q k D : Nat, 2≤q ∧ ∀ (X : Finset G) (d : Nat) (pos neg : X→List T),
      (∀ x,(pos x).length=d) → (∀ x,(neg x).length=d) →
      (∀ x,value e (pos x)=x.val) → (∀ x,value e (neg x)=x.val⁻¹) →
      X.card^2 ≤ factor k D (q*(2*d+1))*(X^q).card := by
  classical
  obtain ⟨K,inst,keys,k,D,nd,all,many,fibres⟩ := OneCut.grammar_fiber e wn
  cases keys with
  | nil => simp at many
  | cons h l =>
    let keys := h::l
    let q := keys.length
    have hq : 2≤q := many
    have free : h∉l := (List.nodup_cons.mp nd).1
    have rank : Fintype.card K=q := by
      have full : keys.toFinset=Finset.univ := Finset.eq_univ_of_forall (by simpa [keys] using all)
      simpa [full,q] using (List.toFinset_card_of_nodup (show keys.Nodup from nd))
    refine ⟨q,k,D,many,?_⟩
    intro X d pos neg lp ln vp vn
    by_cases emp : X=∅
    · simp [emp]
    have xp : 0<X.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr emp)
    let output (x : K→X) : G := (keys.map (fun j => (x j).val)).prod
    let arrays := (Finset.univ : Finset (K→X))
    let outputs := arrays.image output
    let n := q*(2*d+1)
    let P := factor k D n
    have bound (y : G) (hy : y∈outputs) : (arrays.filter (fun x => output x=y)).card ≤ P*X.card^(q-2) := by
      obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hy
      let pre := keys.reverse.flatMap (fun j => neg (z j))
      have pl : pre.length=q*d := by simp [pre,same_length _ _ d (fun j _ => ln _),q]
      have pv : value e pre=(output z)⁻¹ := by
        simp only [pre,bind_value,vn,output]
        exact reversed_incoming keys (fun j => (z j).val)
      let payload := fun (j : K) (u : X) => (if j=h then pre else []) ++ pos u
      let A := arrays.filter (fun x => output x=output z)
      let word := fun (x : K→X) => keys.flatMap (fun j => markCell mark (payload j (x j)))
      have off (x : K→X) : l.flatMap (fun j => markCell mark (payload j (x j))) =
          l.flatMap (fun j => markCell mark (pos (x j))) := by
        apply List.flatMap_congr
        intro j hj
        simp [payload,show j≠h from fun eq => free (eq ▸ hj)]
      have off' (x : K→X) : l.flatMap (fun j => payload j (x j))=l.flatMap (fun j => pos (x j)) := by
        apply List.flatMap_congr
        intro j hj
        simp [payload,show j≠h from fun eq => free (eq ▸ hj)]
      have len (x : K→X) : (word x).length=n := by
        change ((markCell mark (payload h (x h))) ++ l.flatMap (fun j => markCell mark (payload j (x j)))).length=_
        rw [off,List.length_append,same_length l (fun j => markCell mark (pos (x j))) (d+1) (by intro j _; simp [markCell,lp])]
        simp only [payload,ite_true,markCell,List.length_append,List.length_cons,List.length_map,pl,lp,n,q,keys,List.length_cons]
        ring
      have val (x : K→X) : value e ((word x).map Prod.fst)=(output z)⁻¹*output x := by
        dsimp only [word]
        rw [marked_value e mark hm]
        change value e (payload h (x h) ++ l.flatMap (fun j => payload j (x j)))=_
        rw [off',value_append,bind_value]
        simp [payload,pv,vp,output,keys,mul_assoc]
      apply (show A.card ≤ factor k D n*(Fintype.card X)^(keys.length-2) from ?_).trans_eq (by simp [P,q])
      apply fibres X mark payload A n
      · intro j u v; simp only [payload,List.length_append,lp]
      · intro j u v he
        change value e (payload j u)=value e (payload j v) at he
        simp only [payload,value_append,vp,mul_right_inj] at he
        exact Subtype.ext he
      · intro x _; exact len x
      · intro x hx
        rw [val, (Finset.mem_filter.mp hx).2, inv_mul_cancel]
    have expand : arrays.card=∑ y∈outputs,(arrays.filter (fun x => output x=y)).card :=
      Finset.card_eq_sum_card_image _ _
    have upper := Finset.sum_le_sum bound
    rw [←expand] at upper
    simp only [Finset.sum_const,smul_eq_mul] at upper
    have cards : X.card^q ≤ outputs.card * (P*X.card^(q-2)) := by
      simpa [arrays,Fintype.card_fun,rank] using upper
    have outs : outputs⊆X^q := by
      intro g hg
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hg
      exact product_mem _ _ _ (fun j _ => (x j).property)
    have top := cards.trans (Nat.mul_le_mul_right _ (Finset.card_le_card outs))
    apply Nat.le_of_mul_le_mul_right (c := X.card^(q-2)) _ (Nat.pow_pos xp)
    calc
      X.card^2*X.card^(q-2) = X.card^q := by rw [←pow_add]; congr 1; omega
      _ ≤ _ := top
      _ = _ := by dsimp [P,n]; ring

#print axioms product_bound
end WellNestedWordProblem.ProductGrowth

import WNMarkedExchange
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Basic.Real.Basic

/-! The interchangeable strings live in fixed *literal positions* of each
sample, even when a slot is empty. This is the form needed for probability
estimates on sampled equations in a group. -/
namespace WellNestedWordProblem.Exchange.Positions
open WellNestedWordProblem.MarkedExchange
open WellNestedWordProblem.ThreeTree (nsum)
variable {T : Type}

private def decorate (b : Bool) (w : List T) := w.map (fun a => (b,a))

def paint (e : Exchange T) : List (Bool × T) :=
  decorate false e.context.front ++ e.context.afters.flatMap
    (fun (j,w) => decorate true (e.child j) ++ decorate false w)

def overlay (mask : List Bool) (u v : List T) : List T :=
  (mask.zip u).zipWith (fun x y => if x.1 then y else x.2) v

private theorem decorate_choice (b : Bool) (u v : List T) (eq : u.length = v.length) :
    (decorate b u).zipWith (fun x y => if x.1 then y else x.2) v =
      (if b then v else u) := by
  induction u generalizing v with
  | nil => obtain rfl := List.eq_nil_of_length_eq_zero (by simpa using eq.symm); simp [decorate]
  | cons x u ih =>
    cases v with
    | nil => simp at eq
    | cons y v =>
      have short : u.length = v.length := by simpa using eq
      cases b with
      | false => simpa [decorate,List.zipWith] using congrArg (List.cons x) (ih v short)
      | true => simpa [decorate,List.zipWith] using congrArg (List.cons y) (ih v short)

private theorem weight_decor (b : Bool) (w : List T) :
    (decorate b w).map Prod.fst = List.replicate w.length b := by
  simp [decorate,List.map_map,Function.comp_def]

theorem paint_mask (e : Exchange T) :
    (paint e).map Prod.fst = List.replicate e.context.front.length false ++
      (layout e.context e.child).flatMap
        (fun p => List.replicate p.2.1 true ++ List.replicate p.2.2 false) := by
  simp [paint,layout,List.map_flatMap,weight_decor,List.flatMap_map]

theorem paint_plain (e : Exchange T) : (paint e).map Prod.snd = e.fill e := by
  simp [paint,Exchange.fill,write,decorate,List.map_flatMap,List.map_map,Function.comp_def]

private theorem tail_select (as bs : List (Nat × List T)) (v v' : Nat → List T)
    (eq : (as.map (fun (j,w) => (j,(v j).length,w.length))) =
          (bs.map (fun (j,w) => (j,(v' j).length,w.length)))) :
    (as.flatMap (fun (j,w) => decorate true (v j) ++ decorate false w)).zipWith
        (fun x y => if x.1 then y else x.2)
        (bs.flatMap (fun (j,w) => v' j ++ w)) =
      as.flatMap (fun (j,w) => v' j ++ w) := by
  induction as generalizing bs with
  | nil => simp
  | cons a as ih =>
    rcases a with ⟨j,u⟩
    cases bs with
    | nil => simp at eq
    | cons b bs =>
      rcases b with ⟨j',u'⟩
      obtain ⟨⟨rfl,lv,lg⟩,tail⟩ := by simpa only [List.map_cons,List.cons.injEq,Prod.mk.injEq] using eq
      simp only [List.flatMap_cons,List.append_assoc]
      rw [List.zipWith_append (by simpa [decorate] using lv),
          List.zipWith_append (by simpa [decorate] using lg)]
      simp [decorate_choice ..,lv,lg,ih bs tail]

/-- Overlay agrees with grammar-node substitution when the shape records agree. -/
theorem splice (e d : Exchange T) (lf : e.context.front.length = d.context.front.length)
    (ls : layout e.context e.child = layout d.context d.child) :
    overlay ((paint e).map Prod.fst) (e.fill e) (d.fill d) = e.fill d := by
  rw [overlay,←List.zip_of_prod (xs := paint e) rfl (paint_plain e)]
  change ((decorate false e.context.front) ++ _).zipWith _ (d.context.front ++ _) = _
  rw [List.zipWith_append (by simpa [decorate] using lf),decorate_choice _ _ _ lf]
  rw [tail_select _ _ _ _ ls]; rfl

private theorem selected_decor (b : Bool) (w : List T) (f : T → Nat) :
    nsum (decorate b w) (fun t => if t.1 then f t.2 else 0) = if b then nsum w f else 0 := by
  cases b <;> simp [nsum,decorate,List.map_map,Function.comp_def]

theorem selected_count (e : Exchange T) (f : T → Nat) :
    nsum (paint e) (fun t => if t.1 then f t.2 else 0) = e.inside f := by
  simp only [paint,WellNestedWordProblem.ThreeTree.Grammar.nsum_append,WellNestedWordProblem.ThreeTree.Grammar.nsum_flatMap,
    selected_decor,Bool.false_eq_true,↓reduceIte,Nat.add_zero,Nat.zero_add]
  simp [Exchange.inside,Exchange.indices,nsum,List.map_map,Function.comp_def]

private theorem heavy [Fintype I] [Nonempty I] (q : I → Fin m) (w : I → ℝ)
    :
    ∃ c, (∑ i,w i)/(m : ℝ) ≤ ∑ i : I with q i = c, w i := by
  classical
  let : Nonempty (Fin m) := ‹Nonempty I›.map q
  have hm : 0 < m := (q (Classical.choice ‹Nonempty I›)).isLt |> Nat.zero_lt_of_lt
  apply Fintype.exists_le_sum_fiber_of_nsmul_le_sum q
  have ne : (m : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm
  simp [nsmul_eq_mul, mul_div_cancel₀ _ ne]

/-- A single fixed mask works for every pair in a heavy event. The input
weights can be unnormalised; this applies directly to any positive-mass
subevent of a finite atomic distribution. -/
theorem heavy_exchange [Finite T] [Nonempty T] {L : WellNestedMCFG.Language T}
    (wn : WellNestedMCFG.IsWellNestedMCFL L) :
    ∃ k B D : Nat, 0 < k ∧ 0 < B ∧
    ∀ (n : Nat) (I : Type) [Fintype I] (words : I → List (T × Bool))
      (weight : I → ℝ), (∀ i, 0 ≤ weight i) → 0 < ∑ i, weight i →
      (∀ i, (words i).length = n) → (∀ i, (words i).map Prod.fst ∈ L) →
      let f := fun t : T × Bool => if t.2 then 1 else 0
      (∀ i, 2 ≤ nsum (words i) f) →
      ∃ (E : Finset I) (mask : List Bool) (pre : Nat) (spans : List (Nat × Nat × Nat)),
        E.Nonempty ∧ mask.length = n ∧ spans.length ≤ k ∧
        mask = List.replicate pre false ++ spans.flatMap
          (fun p => List.replicate p.2.1 true ++ List.replicate p.2.2 false) ∧
        (∑ i, weight i) ≤ (D * ((n+1)*((k+1)*(((k+1)*((n+1)*(n+1))+1)^k))) : Nat) *
          (∑ i ∈ E, weight i) ∧
        (∀ i ∈ E, let c := nsum (mask.zip (words i)) (fun x => if x.1 then f x.2 else 0)
           nsum (words i) f ≤ 2*B*c ∧ 2*c ≤ nsum (words i) f) ∧
        (∀ i ∈ E, ∀ j ∈ E, (overlay mask (words i) (words j)).map Prod.fst ∈ L) := by
  classical
  obtain ⟨k,B,D,hk,hB,grammar⟩ := of_wellNested wn
  refine ⟨k,B,D,hk,hB,?_⟩
  intro n I inst words weight wnneg wp length accepted f enough
  have nonempty : Nonempty I := by
    by_contra! empty
    let : IsEmpty I := empty
    simp at wp
  let m := D * ((n+1)*((k+1)*(((k+1)*((n+1)*(n+1))+1)^k)))
  obtain ⟨q,cut,split,swap⟩ := grammar n I words length accepted enough
  obtain ⟨c,atleast⟩ := heavy q weight
  let E := Finset.univ.filter (fun i => q i = c)
  have pos : 0 < m := Nat.zero_lt_of_lt (q (Classical.choice nonempty)).isLt
  have ne : E.Nonempty := by
    by_contra! z
    have e : E = ∅ := Finset.not_nonempty_iff_eq_empty.mp (by simpa using z)
    change _ ≤ ∑ i ∈ E, weight i at atleast
    rw [e,Finset.sum_empty] at atleast
    exact (not_lt_of_ge atleast) (div_pos wp (by exact_mod_cast pos))
  obtain ⟨i₀,hi₀⟩ := ne
  have code {i} (hi : i∈E) : q i = c := (Finset.mem_filter.mp hi).2
  let mask := (paint (cut i₀)).map Prod.fst
  let sh := layout (cut i₀).context (cut i₀).child
  have common (i) (hi : i ∈ E) : mask = (paint (cut i)).map Prod.fst := by
    obtain ⟨a,b,_⟩ := swap i₀ i ((code hi₀).trans (code hi).symm)
    simp only [mask,paint_mask,a,b]
  refine ⟨E,mask,_,sh,⟨i₀,hi₀⟩,?_,?_,paint_mask _,?_,?_,?_⟩
  · have hword := (split i₀).1
    have hlen := congrArg List.length (paint_plain (cut i₀))
    simpa [mask,hword] using hlen.trans (hword ▸ length i₀)
  · simpa [sh,layout,Exchange.indices] using (split i₀).2.1
  · rw [mul_comm]
    exact (div_le_iff₀ (by exact_mod_cast pos : (0:ℝ) < m)).mp atleast
  · intro i hi
    rw [common i hi,←(split i).1,←List.zip_of_prod (xs := paint (cut i)) rfl (paint_plain _),selected_count]
    simpa [(split i).1] using And.intro (split i).2.2.2.1 (split i).2.2.2.2
  · intro i hi j hj
    obtain ⟨a,b,ok⟩ := swap i j ((code hi).trans (code hj).symm)
    rw [common i hi,←(split i).1,←(split j).1,splice _ _ a b]
    exact ok

#print axioms heavy_exchange

end WellNestedWordProblem.Exchange.Positions

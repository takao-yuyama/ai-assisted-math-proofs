import WNQuotientRowOverlay
import Mathlib.Data.List.FinRange

/-! When the selected region meets no other unfrozen row, the forward
tester word differs from the receiving word at a single row only. The
common detector then certifies the quotient value of that row. -/
namespace WellNestedWordProblem.Quotient.HybridSound
open WellNestedMCFG WellNestedWordProblem.Quotient.TaggedGrammar WellNestedWordProblem.Quotient.Tester WellNestedWordProblem.Quotient.RepeatedRows WellNestedWordProblem.Quotient.RowOverlay
  WellNestedWordProblem.Quotient.FourBlockTransfer WellNestedWordProblem.NormalizerReduction WellNestedWordProblem.FixedAction
open WellNestedWordProblem.Exchange.Positions (overlay)
attribute [local instance] WNPlane.projectInstance
variable {I U S H X : Type} [Group H] {F K : Subgroup H}

theorem overlay_length (m:List Bool) (xs ys:List X) (a:m.length=xs.length) (b:m.length=ys.length) :
    (overlay m xs ys).length=m.length := by simp [overlay,←a,←b]

theorem receiver (m:List Bool) (xs ys:List X) (a:m.length=xs.length) (b:m.length=ys.length)
    (ok:xs=ys ∨ ∀t∈m,t=false) : overlay m xs ys=xs := by
  induction m generalizing xs ys with
  | nil => cases xs <;> simp_all [overlay] <;> omega
  | cons v m ih =>
    cases xs with
    | nil => simp at a
    | cons x xs =>
      cases ys with
      | nil => simp at b
      | cons y ys =>
        have aa : m.length=xs.length := by simpa using a
        have bb : m.length=ys.length := by simpa using b
        rcases ok with eq|all
        · obtain ⟨rfl,rfl⟩ := List.cons.inj eq
          cases v <;> exact congrArg (x::·) (ih xs xs aa bb (Or.inl rfl))
        · obtain rfl := all v (by simp)
          exact congrArg (x::·) (ih xs ys aa bb (Or.inr (fun t ht=>all t (by simp [ht]))))

theorem fins {n:Nat} : (List.finRange n).map Fin.val=List.range' 0 n := by
  apply List.ext_getElem <;> simp

theorem all_rows {n l:Nat} (nonempty:0<n) (word:I→List (U×Bool)) (width:∀i,(word i).length=l)
    (x y:Fin n→I) (mask:List Bool) (room:n*l ≤ mask.length) :
    overlay (mask.take (l*n)) (rows word (List.ofFn x)) (rows word (List.ofFn y))=
      (List.finRange n).flatMap (fun i:Fin n=>overlay (slice mask i l) (word (x i)) (word (y i))) := by
  let at_ (z:Fin n→I) (i:Nat) := word (z ⟨i%n,Nat.mod_lt _ nonempty⟩)
  have projected (z:Fin n→I) : (List.range' 0 n).flatMap (at_ z)=rows word (List.ofFn z) := by
    rw [←fins]
    simp only [rows,List.ofFn_eq_map,List.flatMap_map]
    apply List.flatMap_congr
    intro i _; simp [at_,Nat.mod_eq_of_lt i.isLt]
  have h := rowwise l (at_ x) (at_ y) mask 0 n (fun i=>width _) (fun i=>width _) (by simpa using room)
  dsimp only at h
  rw [projected x,projected y,←fins] at h
  simp only [List.flatMap_map,Nat.zero_mul,List.drop_zero] at h
  rw [Nat.mul_comm l n,h]
  apply List.flatMap_congr
  intro i _; simp [at_,Nat.mod_eq_of_lt i.isLt]

theorem sound [Fintype U] {norm:F≤Subgroup.normalizer (K:Set H)} {a:U→F} {e:S→H}
    {t:K} {gate:List S} (spelled:WellNestedWordProblem.Exchange.Word.value e gate=(t:H))
    {n l:Nat} (npos:0<n) (word:I→List (U×Bool)) (width:∀i,(word i).length=l)
    (success:∀i,QuotientGroup.mk' (almost (action F K norm)) (WellNestedWordProblem.Exchange.Word.value a ((word i).map Prod.fst))=1)
    (detect:∀xs ys:List (List U),∀w:List U,w.length=l →
      (∀u∈xs,u.length=l ∧ QuotientGroup.mk' (almost (action F K norm)) (WellNestedWordProblem.Exchange.Word.value a u)=1) →
      (∀u∈ys,u.length=l ∧ QuotientGroup.mk' (almost (action F K norm)) (WellNestedWordProblem.Exchange.Word.value a u)=1) →
      ∀v:F,((((xs++w::ys).map (WellNestedWordProblem.Exchange.Word.value a)).prod:F):H)*(t:H)*(v:H)*(t:H)⁻¹=1 →
          QuotientGroup.mk' (almost (action F K norm)) (WellNestedWordProblem.Exchange.Word.value a w)=1)
    (x y:Fin n→I) (bits:List Bool) (j:Fin n)
    (single:∀i:Fin n,i≠j→x i=y i ∨ ∀t∈slice bits i l,t=false)
    (sz:bits.length=(packed (rows word (List.ofFn x)) gate).length)
    (accept:overlay bits (packed (rows word (List.ofFn x)) gate) (packed (rows word (List.ofFn y)) gate)∈language F a e) :
    QuotientGroup.mk' (almost (action F K norm)) (WellNestedWordProblem.Exchange.Word.value a
      ((overlay (slice bits j l) (word (x j)) (word (y j))).map Prod.fst))=1 := by
  let rows_ (z:Fin n→I) := rows word (List.ofFn z)
  let out := overlay bits (packed (rows_ x) gate) (packed (rows_ y) gate)
  have wl (z:Fin n→I) : (rows_ z).length=l*n := by simpa [rows_] using row_length width (List.ofFn z)
  have room : n*l≤bits.length := by rw [sz]; simp [packed,wl,Nat.mul_comm,←show rows_ x=rows word (List.ofFn x) from rfl]
  let mixed (i:Fin n) := (overlay (slice bits i l) (word (x i)) (word (y i))).map Prod.fst
  let explicit (i:Fin n) := (word (x i)).map Prod.fst
  have cap (i:Fin n) : (slice bits i l).length=l := size room i
  have plain (i:Fin n) (ne:i≠j) : mixed i=explicit i := by
    apply congrArg (List.map Prod.fst)
    exact receiver _ _ _ ((cap i).trans (width _).symm) ((cap i).trans (width _).symm)
      ((single i ne).imp (congrArg word) id)
  have touch (i:Fin n) : (mixed i).length=l := by
    rw [show mixed i=_ from rfl,List.length_map,overlay_length _ _ _ ((cap i).trans (width _).symm) ((cap i).trans (width _).symm),cap]
  obtain ⟨u,gateL,gateR⟩ := blocks (rows_ x) (rows_ y) gate bits ((wl x).trans (wl y).symm) sz
  change out.filterMap getU=_ at u
  have forward_ : out.filterMap getU=((List.finRange n).map mixed).flatten := by
    rw [u,wl,all_rows npos word width x y bits room]
    simp [mixed,List.flatMap_def,Function.comp_def]
  have unit := accept.1
  change MullerSchupp.GrammarDifferences.read (evaluate F a e) out=1 at unit
  rw [four _ _ _ _ accept.2,forward_,gateL,gateR,spelled,
    show WellNestedWordProblem.Exchange.Word.value (fun s=>(e s)⁻¹) gate.reverse=(t:H)⁻¹ from (WellNestedWordProblem.Exchange.Word.reversed_incoming gate e).trans (congrArg Inv.inv spelled)] at unit
  obtain ⟨xs,ys,split⟩ := List.append_of_mem (List.mem_finRange j)
  have nd := List.nodup_finRange n
  rw [split,List.nodup_append] at nd
  have noL : j∉xs := fun h=>nd.2.2 j h j (by simp) rfl
  have noR : j∉ys := (List.nodup_cons.mp nd.2.1).1
  have accepted (v:List (Fin n)) (no:j∉v) :
      ∀u∈v.map mixed,u.length=l ∧ QuotientGroup.mk' (almost (action F K norm)) (WellNestedWordProblem.Exchange.Word.value a u)=1 := by
    intro u hu
    obtain ⟨i,mem,rfl⟩ := List.mem_map.mp hu
    refine ⟨touch i,?_⟩
    rw [plain i (fun hi=>no (hi ▸ mem))]
    exact success _
  let v := WellNestedWordProblem.Exchange.Word.value (fun u=>(a u)⁻¹) (out.filterMap getV)
  apply detect (xs.map mixed) (ys.map mixed) (mixed j) (touch j) (accepted _ noL) (accepted _ noR) v
  have mult (us:List (List U)) : WellNestedWordProblem.Exchange.Word.value a us.flatten=(us.map (WellNestedWordProblem.Exchange.Word.value a)).prod := by
    induction us with | nil => rfl | cons u us ih => simp [ih]
  rw [mult,split,List.map_append,List.map_cons] at unit
  exact unit

#print axioms sound
end WellNestedWordProblem.Quotient.HybridSound

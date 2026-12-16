import WNExchangePeriod
import WNExchangeWord

/-! A period-relative polynomial bound on the number of fixed-context
records for finite-order row words. -/
namespace WellNestedWordProblem.Exchange.TorsionRecord
open WellNestedWordProblem.Exchange.Period WellNestedWordProblem.ThreeTree.Grammar WellNestedWordProblem.WellNestedInsertion
open WellNestedWordProblem.ThreeTree (nsum)
open WellNestedWordProblem.Exchange.Word (value value_append)
variable {T G : Type}

abbrev Key (bank k R : Nat) := Fin bank × (Fin k → Fin R × Fin R)

theorem count (b k R : Nat) : Fintype.card (Key b k R) = b * (R*R)^k := by
  simp [Key]

def pieces {k R : Nat} (hr : 0<R) (f : Fin R → T) (code : Fin k → Fin R × Fin R)
    (j : Nat) : List T := if h : j<k then
      let p := code ⟨j,h⟩; segment (periodic hr f) p.1.val p.2.val else []

private theorem plug_same (c : Context T) (x y : Tuple T) (same : ∀ j∈holes c, x j=y j) :
    plug c x = plug c y := by
  apply List.flatMap_congr
  intro a ha; cases a with
  | inl => rfl
  | inr j => exact same j (List.mem_filterMap.mpr ⟨_,ha,rfl⟩)

theorem record [Finite T] [Nonempty T] {L : WellNestedMCFG.Language T}
    (wn : WellNestedMCFG.IsWellNestedMCFL L) :
    ∃ (k B : Nat) (bank : List (Context (T×Bool))),
    ∀ {R : Nat} (hr : 0<R) (letters : Fin R → T×Bool) (n l : Nat),
    let f := periodic hr letters
    let mark := fun a : T×Bool => if a.2 then 1 else 0
    (segment f 0 n).map Prod.fst ∈ L → l < nsum (segment f 0 n) mark →
    k+B*l < nsum (segment f 0 R) mark →
    ∃ entry : Key bank.length k R,
      let c := bank[entry.1]
      let components := pieces hr letters entry.2
      (holes c).Nodup ∧ (∀ j∈holes c, j<k) ∧ (plug c components).map Prod.fst ∈ L ∧
      l < markWeight mark c components ∧ markWeight mark c components ≤ k+B*l := by
  classical
  obtain ⟨N,rs,s,bank,small⟩ := WellNestedWordProblem.Exchange.Torsion.short_fixed wn
  refine ⟨rankCap rs,branchCap rs,bank,?_⟩
  intro R hr letters n l f mark accepted enough short
  obtain ⟨o,c,mem,live,bankWord,low,hi⟩ := small (segment f 0 n) l accepted enough
  have enc := encoded hr letters n mark rs s o (hi.trans_lt short)
  let k := rankCap rs
  let code (i : Fin k) : Fin R × Fin R :=
    if h : i.val ∈ holes o.outside then
      let a := (enc i.val h).choose
      let b := (enc i.val h).choose_spec.choose
      (a,b) else (⟨0,hr⟩,⟨0,hr⟩)
  have part (j : Nat) (hj : j∈holes o.outside) : o.tuple j = pieces hr letters code j := by
    have small : j<k := o.bounded _ hj
    simpa only [pieces,code,small,hj,↓reduceDIte] using (enc _ hj).choose_spec.choose_spec
  have eq := plug_same c o.tuple (pieces hr letters code) (live ▸ part)
  have mass : markWeight mark c (pieces hr letters code) = markWeight mark o.outside o.tuple := by
    unfold markWeight; rw [live]
    exact nsum_eq _ (fun j hj => congrArg (fun t => nsum t mark) (part j hj).symm)
  obtain ⟨i,hi'⟩ := List.mem_iff_get.mp mem
  refine ⟨(i,code),?_⟩
  dsimp only
  change bank[i] = c at hi'
  rw [hi',live,mass,←eq]
  exact ⟨o.unique,o.bounded,bankWord,low,hi⟩

theorem repeat_segment {R : Nat} (hr : 0<R) (letters : Fin R → T) (q : Nat) :
    segment (periodic hr letters) 0 (q*R) =
      (List.replicate q (segment (periodic hr letters) 0 R)).flatten := by
  induction q with
  | zero => simp [WellNestedWordProblem.Exchange.Period.segment]
  | succ q ih =>
    rw [Nat.succ_mul,segment_add,ih]
    have shift := phase hr letters (q*R) R
    simp only [Nat.mul_mod_left, Nat.zero_add] at shift ⊢
    rw [shift,List.replicate_succ']
    simp

/-- Finite order is the only assumption on the period word. Its order is
absent from the record type and therefore absent from the polynomial count. -/
def TorsionRecordLaw [Group G] (e : T → G) : Prop :=
    ∃ (k B : Nat) (bank : List (Context (T×Bool))),
    ∀ {R : Nat} (hr : 0<R) (letters : Fin R → T×Bool) (l : Nat),
    let row := segment (periodic hr letters) 0 R
    let mark := fun a : T×Bool => if a.2 then 1 else 0
    (∃ t : Nat, 0<t ∧ value e (row.map Prod.fst)^t = 1) →
    0 < nsum row mark → k+B*l < nsum row mark →
    ∃ entry : Key bank.length k R,
      let c := bank[entry.1]
      let components := pieces hr letters entry.2
      (holes c).Nodup ∧ (∀ j∈holes c, j<k) ∧ value e ((plug c components).map Prod.fst) = 1 ∧
      l < markWeight mark c components ∧ markWeight mark c components ≤ k+B*l

theorem torsion_record [Group G] [Finite T] [Nonempty T] (e : T → G)
    (wn : WellNestedMCFG.IsWellNestedMCFL {w | value e w=1}) : TorsionRecordLaw e := by
  obtain ⟨k,B,bank,all⟩ := record wn
  refine ⟨k,B,bank,?_⟩
  intro R hr letters l row mark tor pos enough
  obtain ⟨t,ht,unit⟩ := tor
  let q := (l+1)*t
  have vals (n : Nat) : value e (((List.replicate n row).flatten).map Prod.fst) = value e (row.map Prod.fst)^n := by
    induction n with
    | zero => simp [value]
    | succ n ih => simp only [List.replicate_succ,List.flatten_cons,List.map_append,value_append,ih,pow_succ']
  have marks (n : Nat) : nsum (List.replicate n row).flatten mark = n*nsum row mark := by
    induction n with
    | zero => simp
    | succ n ih => simp [List.replicate_succ,nsum_append,ih,Nat.succ_mul,Nat.add_comm]
  apply all hr letters (q*R) l _ _ enough
  · rw [repeat_segment]
    change value e (((List.replicate q row).flatten).map Prod.fst)=1
    rw [vals,show q=t*(l+1) by simp [q,Nat.mul_comm],pow_mul,unit,one_pow]
  · rw [repeat_segment]
    change l < nsum (List.replicate q row).flatten mark
    rw [marks]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self l)
      ((Nat.le_mul_of_pos_right _ ht).trans (Nat.le_mul_of_pos_right _ pos))

#print axioms torsion_record
#print axioms count
end WellNestedWordProblem.Exchange.TorsionRecord

import WNQuotientChartCount
import WNQuotientTester

/-! Independently chosen successful row words have a common detector and
a common number of repetitions. Their ambient derivations admit records
with polynomial entropy per row, uniformly in the detector spelling. -/
namespace WellNestedWordProblem.Quotient.RepeatedRows
open WellNestedMCFG WellNestedWordProblem.Quotient.TaggedGrammar WellNestedWordProblem.Quotient.Tester WellNestedWordProblem.Quotient.FourBlockTransfer
  WellNestedWordProblem.Quotient.RegionInterfaces WellNestedWordProblem.Quotient.RegionTree WellNestedWordProblem.Quotient.RegionPartition WellNestedWordProblem.Quotient.CompressedRules
  WellNestedWordProblem.Quotient.LinearPorts WellNestedWordProblem.NormalizerReduction WellNestedWordProblem.FixedAction
attribute [local instance] WNPlane.projectInstance
variable {I U S N H : Type} [Group H] {Γ : Grammar (Tag U S) N} {F K : Subgroup H} {e : S→H}

def flag (x : U×Bool) : Nat := if x.2 then 1 else 0
def rows (word : I→List (U×Bool)) (zs : List I) := zs.flatMap word

theorem row_length {word : I→List (U×Bool)} (width : ∀i,(word i).length=l) (zs : List I) :
    (rows word zs).length=l*zs.length := by
  induction zs with
  | nil => simp [rows]
  | cons z zs ih => simpa [rows,width,Nat.mul_succ,Nat.add_comm] using congrArg (fun t=>l+t) ih

theorem row_marks {word : I→List (U×Bool)} (marks : ∀i,MCFG.value flag (word i)=p) (zs : List I) :
    MCFG.value flag (rows word zs)=p*zs.length := by
  induction zs with
  | nil => simp [rows]
  | cons z zs ih =>
    change MCFG.value flag (word z++rows word zs)=p*(zs.length+1)
    rw [MCFG.value_append,marks,ih,Nat.mul_succ,Nat.add_comm]

theorem fixes {word : I→List (U×Bool)} (a:U→F) (stab:Subgroup F)
    (each : ∀i,WellNestedWordProblem.Exchange.Word.value a ((word i).map Prod.fst)∈stab) (zs:List I) :
    WellNestedWordProblem.Exchange.Word.value a ((rows word zs).map Prod.fst)∈stab := by
  induction zs with
  | nil => exact stab.one_mem
  | cons z zs ih =>
    change WellNestedWordProblem.Exchange.Word.value a ((word z++rows word zs).map Prod.fst)∈stab
    rw [List.map_append,WellNestedWordProblem.Exchange.Word.value_append]
    exact stab.mul_mem (each z) ih

structure Snapshot (Γ : Grammar (Tag U S) N) (word : I→List (U×Bool)) (gate : List S)
    (z : Fin n→I) (M D k B : Nat) where
  cut : Cut Γ
  root : cut.top.root=Γ.start
  written : output cut.top=[packed (rows word (List.ofFn z)) gate]
  valid : State marked M D cut
  plans : ∀r∈pieces (enclose cut),Packed k B r

theorem family [Fintype U] (wn:Γ.WellNested) (norm:F≤Subgroup.normalizer (K:Set H)) (apart:Disjoint F K)
    (a:U→F) (lang:Γ.language=language F a e) (spell:∀t:K,∃w:List S,WellNestedWordProblem.Exchange.Word.value e w=(t:H))
    {l p M B a₀ k:Nat} (pos:0<M) (branch:0<B) (rank:∀A,Γ.arity A≤k)
    (bounds:∀r∈Γ.rules,r.body.length≤B ∧ MCFG.value marked (terminals r.terms)≤a₀)
    (word:I→List (U×Bool)) (width:∀i,(word i).length=l) (marks:∀i,MCFG.value flag (word i)=p)
    (success:∀i,QuotientGroup.mk' (almost (action F K norm)) (WellNestedWordProblem.Exchange.Word.value a ((word i).map Prod.fst))=1) :
    ∃t:K,∃gate:List S,∃n:Nat,0<n ∧ 2*gate.length≤n ∧ WellNestedWordProblem.Exchange.Word.value e gate=(t:H) ∧
      (∀xs ys:List (List U),∀w:List U,w.length=l →
        (∀u∈xs,u.length=l ∧ QuotientGroup.mk' (almost (action F K norm)) (WellNestedWordProblem.Exchange.Word.value a u)=1) →
        (∀u∈ys,u.length=l ∧ QuotientGroup.mk' (almost (action F K norm)) (WellNestedWordProblem.Exchange.Word.value a u)=1) →
        ∀v:F,((((xs++w::ys).map (WellNestedWordProblem.Exchange.Word.value a)).prod:F):H)*(t:H)*(v:H)*(t:H)⁻¹=1 →
          QuotientGroup.mk' (almost (action F K norm)) (WellNestedWordProblem.Exchange.Word.value a w)=1) ∧
      ∀z:Fin n→I,∃snap:Snapshot Γ word gate z M (B*(M-1)+a₀) k B,
        WellNestedWordProblem.Quotient.ChartCount.Bound k B n p (2*l+1) snap.cut ∧
        MCFG.value marked (output snap.cut.top).flatten=p*n := by
  obtain ⟨t,short,_,detect⟩ := tests F K norm apart a l
  obtain ⟨gate,spelled⟩ := spell t
  let n := 2*gate.length+1
  have pn : 0<n := Nat.zero_lt_succ _
  have ample : 2*gate.length≤n := Nat.le_succ _
  refine ⟨t,gate,n,pn,ample,spelled,detect,?_⟩
  intro z
  let us := rows word (List.ofFn z)
  have hit := fixes a (stabilizer (action F K norm) t) (fun i=>(short _ (by simp [width])).mpr (success i)) (List.ofFn z)
  have accepted := WellNestedWordProblem.Quotient.Tester.accepts F K norm apart a e t us gate spelled hit
  rw [←lang] at accepted
  obtain ⟨c,root,orig,st,packed_⟩ := WellNestedWordProblem.Quotient.ChartSketches.partition marked pos branch wn rank bounds accepted
  let snap : Snapshot Γ word gate z M (B*(M-1)+a₀) k B := ⟨c,root,orig,st,packed_⟩
  have seen : MCFG.value marked (output c.top).flatten=p*n := by
    rw [orig]; simp only [List.flatten_cons,List.flatten_nil,List.append_nil,(counts us gate).1]
    change MCFG.value flag (rows word (List.ofFn z))=_
    rw [row_marks marks,List.length_ofFn]
  have len : (output c.top).flatten.length≤(2*l+1)*n := by
    have u : us.length=l*n := by simpa [us] using row_length width (List.ofFn z)
    rw [orig]
    simp only [packed,List.flatten_cons,List.flatten_nil,List.append_nil,List.length_append,List.length_map,
      List.length_reverse,u]
    nlinarith [ample]
  exact ⟨snap,WellNestedWordProblem.Quotient.ChartCount.bound st packed_ rank pos pn seen.le len,seen⟩

#print axioms family
end WellNestedWordProblem.Quotient.RepeatedRows

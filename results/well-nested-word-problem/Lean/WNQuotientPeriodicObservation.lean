import WNQuotientPeriodicReceiver
import WNQuotientDetectorLimit

namespace WellNestedWordProblem.Quotient.PeriodicBank
open WellNestedMCFG WellNestedWordProblem.Quotient.TaggedGrammar WellNestedWordProblem.Quotient.Tester WellNestedWordProblem.Quotient.RegionInterfaces WellNestedWordProblem.Quotient.RegionTree
open WellNestedWordProblem.Quotient.LiteralSlots WellNestedWordProblem.Quotient.Focus WellNestedWordProblem.Quotient.PeriodicGaps WellNestedWordProblem.Quotient.FourBlockTransfer WellNestedWordProblem.NormalizerReduction
attribute [local instance] WNPlane.projectInstance
variable {U S N H:Type} [Group H] {Γ:Grammar (Tag U S) N} {F K:Subgroup H} {e:S→H}

def flag (u:U×Bool) : Nat := if u.2 then 1 else 0
theorem repeat_weight (r:Word (U×Bool)) (n:Nat) : MCFG.value flag (repeatWord r n)=n*MCFG.value flag r := by
  induction n with
  | zero => simp
  | succ n ih => rw [repeat_succ,MCFG.value_append,ih,Nat.succ_mul,Nat.add_comm]

theorem observe (wn:Γ.WellNested) (norm:F≤Subgroup.normalizer (K:Set H)) (apart:Disjoint F K)
    (a:U→F) (lang:Γ.language=language F a e) (r:Word (U×Bool)) (marks:0<MCFG.value flag r)
    (t:K) (gate:Word S) (spell:WellNestedWordProblem.Exchange.Word.value e gate=(t:H))
    (fix:WellNestedWordProblem.Exchange.Word.value (fun u:U×Bool=>a u.1) r∈stabilizer (action F K norm) t)
    {M B a₀ k:Nat} (pos:0<M) (rank:∀A,Γ.arity A≤k)
    (bounds:∀p∈Γ.rules,p.body.length≤B ∧ MCFG.value marked (terminals p.terms)≤a₀) :
    ∃o:Receiver Γ,Observation F K e t r M (B*(M-1)+a₀) k o := by
  let D := B*(M-1)+a₀
  let n := 3*D*(2*gate.length)+2*(M-1)+1
  let us := repeatWord r n
  have hit : WellNestedWordProblem.Exchange.Word.value a (us.map Prod.fst)∈stabilizer (action F K norm) t := by
    have same : WellNestedWordProblem.Exchange.Word.value a (us.map Prod.fst)=WellNestedWordProblem.Exchange.Word.value (fun u:U×Bool=>a u.1) us :=
      by simp [WellNestedWordProblem.Exchange.Word.value,Function.comp_def]
    rw [same,show us=repeatWord r n from rfl,repeat_value]
    exact (stabilizer _ _).pow_mem fix n
  have accepted := WellNestedWordProblem.Quotient.Tester.accepts F K norm apart a e t us gate spell hit
  rw [←lang] at accepted
  have measure := counts us gate
  have adequate : 3*(B*(M-1)+a₀)*MCFG.value separator [packed us gate].flatten+2*(M-1)<2*MCFG.value marked [packed us gate].flatten := by
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil,measure.1,measure.2]
    change 3*D*(2*gate.length)+2*(M-1)<2*MCFG.value flag (repeatWord r n)
    rw [repeat_weight]
    have big : n≤n*MCFG.value flag r := Nat.le_mul_of_pos_right _ marks
    dsimp [n] at *; omega
  obtain ⟨p,ext,top,head,orig,out,width,low,high,clean,two,lin⟩ :=
    separate_in_accepted (G:=Γ) accepted marked separator pos wn rank bounds adequate
  exact ⟨⟨p,ext,top,gate,n⟩,out,head,orig,spell,clean,two,lin,width,low,high⟩

#print axioms observe
end WellNestedWordProblem.Quotient.PeriodicBank

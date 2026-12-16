import WNQuotientPeriodicBankContext
import WNQuotientPeriodicObservation

/-! Freeze a finite region type along the detector net for one periodic
row. Its resulting context is valid for every compatible clean donor,
including donors seen along other rows. -/
namespace WellNestedWordProblem.Quotient.PeriodicBank
open Filter WellNestedMCFG WellNestedWordProblem.Quotient.TaggedGrammar WellNestedWordProblem.Quotient.Tester WellNestedWordProblem.Quotient.RegionInterfaces
open WellNestedWordProblem.Quotient.WordSegments WellNestedWordProblem.Quotient.PeriodicTypes WellNestedWordProblem.Quotient.PeriodicGaps WellNestedWordProblem.Quotient.DetectorLimit
open WellNestedWordProblem.Quotient.LiteralSlots WellNestedWordProblem.Quotient.FourBlockTransfer WellNestedWordProblem.NormalizerReduction WellNestedWordProblem.FixedAction
open WellNestedWordProblem.ThreeTree.Grammar (Context plug holes)
open scoped Filter
attribute [local instance] WNPlane.projectInstance
variable {U S N H:Type} [Group H] {Γ:Grammar (Tag U S) N} {F K:Subgroup H} {e:S→H}

def GoodContext (Γ:Grammar (Tag U S) N) (ρ:F→*MulAut K) (a:U→F) (z:Profile N) (c:Context (U×Bool)) :=
  holes c=z.2.2.2 ∧ ∀d:Piece Γ,Donor z d→QuotientGroup.mk' (almost ρ)
    (WellNestedWordProblem.Exchange.Word.value (fun u:U×Bool=>a u.1) (plug c (projection d)))=1

theorem context_for_row [Fintype U] [Fintype N] (wn:Γ.WellNested) (norm:F≤Subgroup.normalizer (K:Set H))
    (apart:Disjoint F K) (a:U→F) (lang:Γ.language=language F a e)
    (spell:∀t:K,∃w:Word S,WellNestedWordProblem.Exchange.Word.value e w=(t:H)) (r:Word (U×Bool)) (marks:0<MCFG.value flag r)
    (period:QuotientGroup.mk' (almost (action F K norm)) (WellNestedWordProblem.Exchange.Word.value (fun u:U×Bool=>a u.1) r)=1)
    {M B a₀ k:Nat} (pos:0<M) (rank:∀A,Γ.arity A≤k)
    (bounds:∀p∈Γ.rules,p.body.length≤B ∧ MCFG.value marked (terminals p.terms)≤a₀) :
    ∃(i:Finset F) (o:Receiver Γ),Observation F K e (detector (action F K norm) i) r M (B*(M-1)+a₀) k o ∧
      o.profile∈palette k ∧ ∃c,GoodContext Γ (action F K norm) a o.profile c := by
  classical
  let ρ := action F K norm
  let val := WellNestedWordProblem.Exchange.Word.value (fun u:U×Bool=>a u.1) r
  let observed (i:Finset F) (o:Receiver Γ) := Observation F K e (detector ρ i) r M (B*(M-1)+a₀) k o
  have many : ∀ᶠi:Finset F in atTop,∃o:Receiver Γ,observed i o := by
    filter_upwards [converges ρ val] with i fixed
    obtain ⟨gate,eq⟩ := spell (detector ρ i)
    exact observe wn norm apart a lang r marks _ gate eq (fixed.mpr period) pos rank bounds
  obtain ⟨_,base,_⟩ := many.exists
  let rows (i:Finset F) := if h:∃o,observed i o then h.choose else base
  have chosen : ∀ᶠi in atTop,observed i (rows i) := many.mono (fun i h=>by simp only [rows,dite_eq_left h]; exact h.choose_spec)
  have someType : ∃ᶠi in atTop,∃z∈palette (N:=N) k,observed i (rows i) ∧ (rows i).profile=z := by
    apply chosen.frequently.mono
    intro i hi
    exact ⟨_,profile_mem rank hi.around hi.linear hi.two,hi,rfl⟩
  obtain ⟨z,member,cofinal⟩ := (palette k).frequently_exists.mp someType
  let good (v:Nat→Word (U×Bool)) := ∃d:Piece Γ,Donor z d ∧ projection d=v
  obtain ⟨c,keys,identity⟩ := uniform_context ρ (fun u:U×Bool=>a u.1) r period
    (fun i=>(rows i).view) (fun i=>(rows i).copies) (fun i=>observed i (rows i) ∧ (rows i).profile=z)
    z.2.2.2 good (cofinal.mono (by
      rintro i h
      refine ⟨h,(rows i).key_order.trans (congrArg (fun p:Profile N=>p.2.2.2) h.2),?_⟩
      intro w hw
      rw [←h.1.spelling]
      exact of_gap _ _ hw)) (by
      rintro i h _ ⟨d,hd,rfl⟩
      exact h.1.exchange norm apart a lang d (h.2.symm ▸ hd))
  obtain ⟨i,hi,eq⟩ := cofinal.exists
  refine ⟨i,rows i,hi,eq ▸ member,c,?_⟩
  rw [eq]
  exact ⟨keys,fun d hd=>identity _ ⟨d,hd,rfl⟩⟩

#print axioms context_for_row
end WellNestedWordProblem.Quotient.PeriodicBank

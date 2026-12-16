import WNQuotientPeriodicBankFamily
import WNQuotientPeriodicMarks

/-! The torsion-record law for the quotient F/almost, from the genuine
tagged testers of the ambient word problem. The bank is fixed before
the input period, its order, and the locations of its marks. -/
namespace WellNestedWordProblem.Quotient.PeriodicBank
open WellNestedMCFG WellNestedWordProblem.Quotient.TaggedGrammar WellNestedWordProblem.Quotient.Tester WellNestedWordProblem.Quotient.RegionInterfaces
open WellNestedWordProblem.Quotient.WordSegments WellNestedWordProblem.Quotient.PeriodicTypes WellNestedWordProblem.Quotient.PeriodicGaps WellNestedWordProblem.Quotient.DetectorLimit
open WellNestedWordProblem.Quotient.LiteralSlots WellNestedWordProblem.Quotient.PhysicalSlots WellNestedWordProblem.Quotient.FourBlockTransfer WellNestedWordProblem.NormalizerReduction WellNestedWordProblem.FixedAction
open WellNestedWordProblem.ThreeTree.Grammar (Context plug holes markWeight nsum_eq)
open WellNestedWordProblem.Exchange.Period WellNestedWordProblem.Exchange.TorsionRecord
open WellNestedWordProblem.ThreeTree (nsum)
attribute [local instance] WNPlane.projectInstance
variable {U S N H:Type} [Group H] {Γ:Grammar (Tag U S) N} {F K:Subgroup H} {e:S→H}

private theorem same_plug (c:Context U) (s v:Nat→Word U) (eq:∀j∈holes c,s j=v j) :
    plug c s=plug c v := by
  apply List.flatMap_congr
  intro x hx
  cases x with
  | inl a => rfl
  | inr j => exact eq j (List.mem_filterMap.mpr ⟨_,hx,rfl⟩)

theorem quotient_record [Fintype U] [Fintype N] (wn:Γ.WellNested) (norm:F≤Subgroup.normalizer (K:Set H))
    (apart:Disjoint F K) (a:U→F) (lang:Γ.language=language F a e)
    (spell:∀t:K,∃w:Word S,WellNestedWordProblem.Exchange.Word.value e w=(t:H)) :
    TorsionRecordLaw (fun u=>QuotientGroup.mk' (almost (action F K norm)) (a u)) := by
  classical
  let ρ := action F K norm
  let q := QuotientGroup.mk' (almost ρ)
  let k := Finset.univ.sup Γ.arity
  have rank (A:N) : Γ.arity A≤k := Finset.le_sup (f:=Γ.arity) (Finset.mem_univ A)
  let rs := Γ.rules_finite.toFinset.toList
  let B := (rs.map (fun p=>p.body.length)).sum
  let a₀ := (rs.map (fun p=>MCFG.value marked (terminals p.terms))).sum
  have bounds (p) (hp:p∈Γ.rules) : p.body.length≤B ∧ MCFG.value marked (terminals p.terms)≤a₀ := by
    have mem:p∈rs := by simpa [rs] using hp
    exact ⟨List.single_le_sum (fun n _=>Nat.zero_le n) _ (List.mem_map_of_mem mem),List.single_le_sum
      (fun n _=>Nat.zero_le n) _ (List.mem_map_of_mem mem)⟩
  let cap := max (3*k) a₀
  let table (z:Profile N) := if h:∃c,GoodContext Γ ρ a z c then h.choose else []
  let bank := (palette (N:=N) k).toList.map table
  refine ⟨cap,B,bank,?_⟩
  intro R hr letters l row mark tor pos many
  obtain ⟨t₀,tpos,unit⟩ := tor
  let r := repeatWord row t₀
  have comm (w:Word (U×Bool)) : q (WellNestedWordProblem.Exchange.Word.value (fun u:U×Bool=>a u.1) w)=
      WellNestedWordProblem.Exchange.Word.value (fun u=>q (a u)) (w.map Prod.fst) := by
    simp [WellNestedWordProblem.Exchange.Word.value,map_list_prod,List.map_map,Function.comp_def]
  have period : q (WellNestedWordProblem.Exchange.Word.value (fun u:U×Bool=>a u.1) r)=1 := by
    rw [show r=repeatWord row t₀ from rfl,repeat_value,map_pow,comm]
    exact unit
  have marks : 0<MCFG.value flag r := by
    rw [show r=repeatWord row t₀ from rfl,repeat_weight]
    exact Nat.mul_pos tpos pos
  obtain ⟨i,o,h,mem,existsCtx⟩ := context_for_row wn norm apart a lang spell r marks period
    (Nat.zero_lt_succ l) rank bounds
  let c := table o.profile
  have existsHere : ∃v,GoodContext Γ ρ a o.profile v := existsCtx
  have valid : GoodContext Γ ρ a o.profile c := by unfold c table; rw [dif_pos existsHere]; exact existsHere.choose_spec
  have inBank : c∈bank := List.mem_map.mpr ⟨o.profile,by simpa using mem,rfl⟩
  have perm := occurs_once o.region o.top o.ext h.around
  have order : (holes c).Perm (List.range (slots o.region).length) := valid.1 ▸ perm
  have bounded (j:Nat) (hj:j∈holes c) : j<cap :=
    ((List.mem_range.mp (order.mem_iff.mp hj)).trans_le h.width).trans_le (le_max_left ..)
  have actual := valid.2 o.region ⟨rfl,rfl,rfl,h.clean⟩
  have cost : B*l+a₀ ≤ cap+B*l := by dsimp [cap]; omega
  change cap+B*l < nsum row flag at many
  have plenty : B*((l+1)-1)+a₀ < nsum row flag := by simpa only [Nat.add_sub_cancel] using cost.trans_lt many
  have spans := h.phases hr letters t₀ c valid.1 plenty
  let code (j:Fin cap) : Fin R×Fin R := if live:j.val∈holes c then
    let phase := spans j.val live
    (phase.choose,phase.choose_spec.choose) else (⟨0,hr⟩,⟨0,hr⟩)
  have eq (j:Nat) (hj:j∈holes c) : projection o.region j=pieces hr letters code j := by
    simp only [pieces,code,bounded j hj,hj,↓reduceDIte]
    exact (spans j hj).choose_spec.choose_spec
  obtain ⟨index,atIndex⟩ := List.mem_iff_get.mp inBank
  refine ⟨(index,code),?_⟩
  change bank[index]=c at atIndex
  dsimp only
  rw [atIndex]
  have total := h.mass c valid.1
  have mass : markWeight flag c (pieces hr letters code)=markWeight flag c (projection o.region) := by
    unfold markWeight
    exact nsum_eq _ (fun j hj=>congrArg (fun w=>nsum w flag) (eq j hj).symm)
  refine ⟨order.nodup_iff.mpr List.nodup_range,bounded,?_,?_,?_⟩
  · rw [←same_plug c _ _ eq,←comm]
    exact actual
  · change l < markWeight flag c _
    rw [mass,total]; exact h.low
  · change markWeight flag c _≤cap+B*l
    rw [mass,total]
    exact h.high.trans (by simpa using cost)

#print axioms quotient_record
end WellNestedWordProblem.Quotient.PeriodicBank

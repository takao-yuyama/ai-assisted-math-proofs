import WNQuotientPeriodicObservation
import WNExchangeTorsionRecord

namespace WellNestedWordProblem.Quotient.PeriodicBank
open WellNestedMCFG WellNestedWordProblem.Quotient.TaggedGrammar WellNestedWordProblem.Quotient.Tester WellNestedWordProblem.Quotient.RegionInterfaces WellNestedWordProblem.Quotient.RegionTree
open WellNestedWordProblem.Quotient.Focus WellNestedWordProblem.Quotient.LiteralSlots WellNestedWordProblem.Quotient.PhysicalSlots WellNestedWordProblem.Quotient.PeriodicTypes
open WellNestedWordProblem.Quotient.WordSegments WellNestedWordProblem.Quotient.PeriodicGaps WellNestedWordProblem.Exchange.Period
open WellNestedWordProblem.ThreeTree.Grammar (Context holes markWeight)
open WellNestedWordProblem.ThreeTree (nsum)
variable {U S N H:Type} [Group H] {Γ:Grammar (Tag U S) N}
variable {F K:Subgroup H} {e:S→H} {t:K} {r:Word (U×Bool)} {M D k:Nat} {o:Receiver Γ}

theorem flag_projection (w:List (Tag U S)) : MCFG.value flag (w.filterMap getMarkedU)=MCFG.value marked w := by
  induction w with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [List.filterMap_cons,getMarkedU,flag,marked,ih]

theorem Observation.mass (h:Observation F K e t r M D k o) (c:Context (U×Bool)) (order:holes c=o.profile.2.2.2) :
    markWeight flag c (projection o.region)=MCFG.value marked (slots o.region).flatten := by
  unfold markWeight
  rw [order]
  have perm := occurs_once o.region o.top o.ext h.around
  let f (j:Nat) := nsum (projection o.region j) flag
  have reorder := (perm.map f).sum_eq
  change nsum o.profile.2.2.2 f=_
  rw [show nsum o.profile.2.2.2 f=nsum (List.range (slots o.region).length) f from reorder]
  have one (j:Nat) : f j=MCFG.value marked ((slots o.region).getD j []) := flag_projection _
  have list := congrArg (List.map (MCFG.value marked)) (MCFG.map_getD_range (slots o.region) [])
  change ((List.range (slots o.region).length).map f).sum=_
  simp only [List.map_map,Function.comp_def] at list
  rw [show f=(fun j=>MCFG.value marked ((slots o.region).getD j [])) from funext one,list]
  exact (by induction (slots o.region) with | nil => rfl | cons x xs ih => simpa [MCFG.value_append] using ih)

theorem repeat_join (r:Word U) (a b:Nat) : repeatWord r (a+b)=repeatWord r a++repeatWord r b := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_add,repeat_succ,repeat_succ,ih,List.append_assoc]

theorem repeat_nested (r:Word U) (t n:Nat) : repeatWord (repeatWord r t) n=repeatWord r (n*t) := by
  induction n with
  | zero => simp
  | succ n ih => rw [repeat_succ,ih,Nat.succ_mul,Nat.add_comm,repeat_join]

theorem Observation.phases {R:Nat} (hr:0<R) (letters:Fin R→U×Bool) (t₀:Nat)
    (h:Observation F K e t (repeatWord (segment (periodic hr letters) 0 R) t₀) M D k o)
    (c:Context (U×Bool)) (order:holes c=o.profile.2.2.2) (heavy:D<nsum (segment (periodic hr letters) 0 R) flag) :
    ∀j∈holes c,∃a n:Fin R,projection o.region j=segment (periodic hr letters) a.val n.val := by
  intro j mem
  have key : j∈keys o.view := o.key_order.symm ▸ order ▸ mem
  have ins := of_slot o.view (projection o.region) key
  rw [h.spelling,repeat_nested,show repeatWord (segment (periodic hr letters) 0 R) (o.copies*t₀) =
    segment (periodic hr letters) 0 ((o.copies*t₀)*R) from (WellNestedWordProblem.Exchange.TorsionRecord.repeat_segment hr letters _).symm] at ins
  obtain ⟨before,after,eq⟩ := ins
  have here := part (periodic hr letters) _ before (projection o.region j) after eq.symm
  have upper := WellNestedWordProblem.ThreeTree.Grammar.nsum_member (holes c) (fun i=>nsum (projection o.region i) flag) mem
  change _ ≤ markWeight flag c (projection o.region) at upper
  rw [h.mass c order] at upper
  have less := upper.trans_lt (h.high.trans_lt heavy)
  refine ⟨⟨before.length%R,Nat.mod_lt _ hr⟩,⟨_,short_part hr letters flag _ _ (here ▸ less)⟩,?_⟩
  exact here.trans (phase hr letters _ _)

#print axioms Observation.mass
#print axioms Observation.phases
end WellNestedWordProblem.Quotient.PeriodicBank

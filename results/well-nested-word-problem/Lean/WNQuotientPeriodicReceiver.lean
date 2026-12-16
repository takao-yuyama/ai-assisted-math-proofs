import WNQuotientTester
import WNQuotientPeriodicTypes
import WNQuotientPeriodicBankWords

/-! An observed region of a concrete four-block tester. Its projected
forward pieces and its external gaps occupy their original positions
in the marked word; every clean donor of the same type can replace it. -/
namespace WellNestedWordProblem.Quotient.PeriodicBank
open WellNestedMCFG WellNestedWordProblem.Quotient.TaggedGrammar WellNestedWordProblem.Quotient.Tester WellNestedWordProblem.Quotient.RegionInterfaces
open WellNestedWordProblem.Quotient.LiteralSlots WellNestedWordProblem.Quotient.Focus WellNestedWordProblem.Quotient.SlotTemplate WellNestedWordProblem.Quotient.PhysicalSlots
open WellNestedWordProblem.Quotient.PeriodicTypes WellNestedWordProblem.Quotient.WordSegments WellNestedWordProblem.Quotient.PeriodicGaps WellNestedWordProblem.Quotient.FourBlockTransfer
open WellNestedWordProblem.Quotient.RegionTree WellNestedWordProblem.NormalizerReduction
attribute [local instance] WNPlane.projectInstance
variable {U S N H:Type} [Group H] {Γ:Grammar (Tag U S) N}

structure Receiver (Γ:Grammar (Tag U S) N) where
  region : Piece Γ
  ext : Piece Γ
  top : Piece Γ
  gate : List S
  copies : Nat

def Receiver.view (o:Receiver Γ) := WellNestedWordProblem.Quotient.WordSegments.split getMarkedU (template o.region o.ext).flatten
def Receiver.profile (o:Receiver Γ) := WellNestedWordProblem.Quotient.PeriodicTypes.profile o.region o.ext
def projection (d:Piece Γ) (j:Nat) := ((slots d).getD j []).filterMap getMarkedU

theorem Receiver.key_order (o:Receiver Γ) : keys o.view=o.profile.2.2.2 :=
  WellNestedWordProblem.Quotient.WordSegments.key_order .. 

def Donor (z:Profile N) (d:Piece Γ) := d.root=z.1 ∧ d.ports=z.2.1 ∧ shape d.terms=z.2.2.1 ∧
  MCFG.value separator (slots d).flatten=0

structure Observation (F K:Subgroup H) (e:S→H) (t:K) (r:Word (U×Bool)) (M D k:Nat)
    (o:Receiver Γ) : Prop where
  around : Around o.region o.top o.ext
  head : o.top.root=Γ.start
  origin : output o.top=[packed (repeatWord r o.copies) o.gate]
  gate_value : WellNestedWordProblem.Exchange.Word.value e o.gate=(t:H)
  clean : MCFG.value separator (slots o.region).flatten=0
  two : o.region.ports.length≤2
  linear : WellNestedWordProblem.Quotient.LinearPorts.Linear o.region
  width : (slots o.region).length≤3*k
  low : M≤MCFG.value marked (slots o.region).flatten
  high : MCFG.value marked (slots o.region).flatten≤D

variable {F K:Subgroup H} {e:S→H} {t:K} {r:Word (U×Bool)} {M D k:Nat} {o:Receiver Γ}

theorem Observation.spelling (h:Observation F K e t r M D k o) :
    (words o.view (projection o.region)).flatten=repeatWord r o.copies := by
  let tokens := (template o.region o.ext).flatten
  let old := fun j => (slots o.region).getD j []
  have flat : ((template o.region o.ext).map (place old)).flatten=place old tokens := by
    exact MCFG.Regroup.flatten_map_flatMap _ _
  have orig : place old tokens=packed (repeatWord r o.copies) o.gate := by
    rw [←flat,actual _ _ _ rfl,show [evalTerms o.region.fills o.region.terms]=o.ext.fills from h.around.fills.symm]
    change (output o.ext).flatten=_
    simp [h.around.reconstruct,h.origin]
  rw [←WellNestedWordProblem.Quotient.Tester.marked_projection (repeatWord r o.copies) o.gate,←orig]
  exact (WellNestedWordProblem.Quotient.WordSegments.read getMarkedU tokens old).symm

theorem Observation.exchange (h:Observation F K e t r M D k o)
    (norm:F≤Subgroup.normalizer (K:Set H)) (apart:Disjoint F K) (a:U→F)
    (lang:Γ.language=language F a e) (d:Piece Γ) (ok:Donor o.profile d) :
    WellNestedWordProblem.Exchange.Word.value (fun u:U×Bool => a u.1) (words o.view (projection d)).flatten∈stabilizer (action F K norm) t := by
  have result := donor_stabilizes F K norm apart a e t lang o.region o.ext o.top d h.around h.head
    _ _ h.gate_value h.origin h.clean ok.2.2.2 ok.1 ok.2.1 ok.2.2.1
  unfold Receiver.view projection
  rw [←WellNestedWordProblem.Quotient.WordSegments.read getMarkedU (template o.region o.ext).flatten (fun j=>(slots d).getD j [])]
  simpa only [←forget_marks,WellNestedWordProblem.Exchange.Word.value,List.map_map,Function.comp_def] using result

#print axioms Observation.spelling
#print axioms Observation.exchange
end WellNestedWordProblem.Quotient.PeriodicBank

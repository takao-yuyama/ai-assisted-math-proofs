import WNQuotientTaggedGrammar
import WNQuotientWordSegments
import WNQuotientFourBlockTransfer

/-! The concrete tester is a row word followed by a detector spelling,
the reverse row and the reverse detector. A separator-free compatible
donor changes neither occurrence of the detector. -/
namespace WellNestedWordProblem.Quotient.Tester
open WellNestedMCFG WellNestedWordProblem.Quotient.TaggedGrammar WellNestedWordProblem.Quotient.RegionInterfaces WellNestedWordProblem.Quotient.LiteralSlots
  WellNestedWordProblem.Quotient.Focus WellNestedWordProblem.Quotient.SlotTemplate WellNestedWordProblem.Quotient.PhysicalSlots WellNestedWordProblem.Quotient.FourBlockTransfer
  WellNestedWordProblem.NormalizerReduction
open MullerSchupp.GrammarDifferences (read)
attribute [local instance] WNPlane.projectInstance
variable {U S H N : Type} [Group H]

def packed (us : List (U×Bool)) (gate : List S) : List (Tag U S) :=
  us.map (fun x => .forward x.1 x.2)++gate.map .leftGate++
  us.reverse.map (fun x => .backward x.1)++gate.reverse.map .rightGate

theorem sorted (us : List (U×Bool)) (gate : List S) : ((packed us gate).map stage).Pairwise (·≤·) := by
  simp [packed,List.map_map,Function.comp_def,stage,List.map_const',List.pairwise_append,List.mem_replicate]
  all_goals grind

def getMarkedU : Tag U S→Option (U×Bool) | .forward x b => some (x,b) | _ => none

theorem marked_projection (us : List (U×Bool)) (gate : List S) :
    (packed us gate).filterMap getMarkedU=us := by
  simp [packed,List.filterMap_map,Function.comp_def,getMarkedU]

theorem forget_marks (w : List (Tag U S)) : (w.filterMap getMarkedU).map Prod.fst=w.filterMap getU := by
  induction w with
  | nil => rfl
  | cons t w ih => cases t with
    | forward x b => exact congrArg (List.cons x) ih
    | leftGate _ | backward _ | rightGate _ => exact ih

theorem projections (us : List (U×Bool)) (gate : List S) :
    (packed us gate).filterMap getU=us.map Prod.fst ∧ (packed us gate).filterMap getL=gate ∧
    (packed us gate).filterMap getV=(us.map Prod.fst).reverse ∧ (packed us gate).filterMap getR=gate.reverse := by
  simp [packed,List.filterMap_map,Function.comp_def,getU,getL,getV,getR,List.map_reverse]

theorem counts (us : List (U×Bool)) (gate : List S) :
    MCFG.value marked (packed us gate)=MCFG.value (fun x : U×Bool => if x.2 then 1 else 0) us ∧
    MCFG.value separator (packed us gate)=2*gate.length := by
  simp [packed,marked,separator,MCFG.value,List.map_map,Function.comp_def,List.map_const',Nat.two_mul]

theorem accepts (F K : Subgroup H) (norm : F≤Subgroup.normalizer (K:Set H)) (apart : Disjoint F K)
    (a : U→F) (e : S→H) (t : K) (us : List (U×Bool)) (gate : List S)
    (spell : WellNestedWordProblem.Exchange.Word.value e gate=(t:H)) (fix : WellNestedWordProblem.Exchange.Word.value a (us.map Prod.fst)∈stabilizer (action F K norm) t) :
    packed us gate∈language F a e := by
  obtain ⟨u,l,v,r⟩ := projections us gate
  refine ⟨?_,sorted us gate⟩
  rw [four _ _ _ _ (sorted us gate),u,l,v,r,spell]
  have neg (xs : List U) : WellNestedWordProblem.Exchange.Word.value (fun x => (a x)⁻¹) xs.reverse=(WellNestedWordProblem.Exchange.Word.value a xs)⁻¹ :=
    WellNestedWordProblem.Exchange.Word.reversed_incoming xs a
  have rev : WellNestedWordProblem.Exchange.Word.value (fun s => (e s)⁻¹) gate.reverse=(t:H)⁻¹ :=
    (WellNestedWordProblem.Exchange.Word.reversed_incoming gate e).trans (congrArg Inv.inv spell)
  rw [neg,rev]
  exact (four_blocks F K norm apart _ _ t).mpr ⟨mul_inv_cancel _,fix⟩

private theorem clean_slot {G : Grammar (Tag U S) N} (p : Piece G) (charge : MCFG.value separator (slots p).flatten=0) (j : Nat) :
    ((slots p).getD j []).filterMap getL=[] ∧ ((slots p).getD j []).filterMap getR=[] := by
  have free (w : List (Tag U S)) (none : MCFG.value separator w=0) (t : Tag U S) (inside : t∈w) : separator t=0 := by
    induction w with
    | nil => simp at inside
    | cons x xs ih =>
      rw [MCFG.value_cons,Nat.add_eq_zero_iff] at none
      rcases List.mem_cons.mp inside with rfl|mem
      · exact none.1
      · exact ih none.2 mem
  cases h : (slots p)[j]? with
  | none => simp [List.getD,h]
  | some w =>
    have member := List.mem_of_getElem? h
    simp only [List.getD,h,Option.getD_some]
    constructor <;> apply List.filterMap_eq_nil_iff.mpr <;> intro t ht <;>
      have no := free _ charge t (List.mem_flatten.mpr ⟨w,member,ht⟩) <;> cases t <;> simp_all [separator,getL,getR]

theorem unchanged {G : Grammar (Tag U S) N} (p d : Piece G) (cp : MCFG.value separator (slots p).flatten=0)
    (cd : MCFG.value separator (slots d).flatten=0) (tokens : List (Tag U S ⊕ Nat)) :
    let origin := place (fun j => (slots p).getD j []) tokens
    let result := place (fun j => (slots d).getD j []) tokens
    result.filterMap getL=origin.filterMap getL ∧ result.filterMap getR=origin.filterMap getR := by
  constructor <;> apply WellNestedWordProblem.Quotient.WordSegments.same_projection
  · intro j; exact (clean_slot d cd j).1.trans (clean_slot p cp j).1.symm
  · intro j; exact (clean_slot d cd j).2.trans (clean_slot p cp j).2.symm

private theorem single {X : Type} (xs : List (List X)) (len : xs.length=1) : xs=[xs.flatten] := by
  cases xs with | nil => simp at len | cons x xs => cases xs <;> simp_all

theorem donor_stabilizes {G : Grammar (Tag U S) N} (F K : Subgroup H) (norm : F≤Subgroup.normalizer (K:Set H))
    (apart : Disjoint F K) (a : U→F) (e : S→H) (t : K) (grammar : G.language=language F a e)
    (p ext top d : Piece G) (out : Around p top ext) (head : top.root=G.start)
    (us : List (U×Bool)) (gate : List S) (spell : WellNestedWordProblem.Exchange.Word.value e gate=(t:H))
    (origin : output top=[packed us gate]) (cp : MCFG.value separator (slots p).flatten=0)
    (cd : MCFG.value separator (slots d).flatten=0) (named : d.root=p.root) (equalPorts : d.ports=p.ports)
    (sh : shape d.terms=shape p.terms) :
    WellNestedWordProblem.Exchange.Word.value a ((place (fun j => (slots d).getD j []) (template p ext).flatten).filterMap getU)
      ∈stabilizer (action F K norm) t := by
  let toks := (template p ext).flatten
  let old := fun j => (slots p).getD j []
  let new_ := fun j => (slots d).getD j []
  have flat (f : Nat→List (Tag U S)) : ((template p ext).map (place f)).flatten=place f toks := by
    exact MCFG.Regroup.flatten_map_flatMap _ _
  have orig : place old toks=packed us gate := by
    rw [←flat,actual _ _ _ rfl,show [evalTerms p.fills p.terms]=ext.fills from out.fills.symm]
    change (output ext).flatten=_
    simp [out.reconstruct,origin]
  obtain ⟨l,r⟩ := unchanged p d cp cd toks
  change (place new_ toks).filterMap getL=(place old toks).filterMap getL at l
  change (place new_ toks).filterMap getR=(place old toks).filterMap getR at r
  obtain ⟨_,ol,_,orr⟩ := projections us gate
  rw [orig,ol] at l
  rw [orig,orr] at r
  have ok := WellNestedWordProblem.Quotient.PhysicalSlots.accepts p ext top d out named equalPorts sh
  rw [head] at ok
  have hw : place new_ toks∈G.language := by
    have conj := single _ (ok.arity.trans G.start_arity)
    rw [conj] at ok
    change G.Derives G.start [place new_ toks]
    simpa only [flat] using ok
  rw [grammar] at hw
  have unit := hw.1
  rw [four _ _ _ _ hw.2,l,r,spell,show WellNestedWordProblem.Exchange.Word.value (fun s => (e s)⁻¹) gate.reverse=(t:H)⁻¹
    from (WellNestedWordProblem.Exchange.Word.reversed_incoming gate e).trans (congrArg Inv.inv spell)] at unit
  exact ((four_blocks F K norm apart _ _ t).mp unit).2

#print axioms accepts
#print axioms donor_stabilizes
end WellNestedWordProblem.Quotient.Tester

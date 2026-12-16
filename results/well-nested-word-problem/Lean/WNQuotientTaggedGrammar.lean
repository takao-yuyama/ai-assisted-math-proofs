import WNBoundedSlices
import WNNormalizerFourWords
import WNPlaneObstruction
import WNExchangeWord
import Mathlib.Tactic.DeriveFintype

/-! Four disjoint alphabet blocks retain the detector's spelling under
region exchange. A Boolean on forward letters carries the marks without
altering their evaluation or the grammar's width from one tester to the next. -/
namespace WellNestedWordProblem.Quotient.TaggedGrammar
open WellNestedMCFG WellNestedWordProblem.NormalizerReduction WellNestedWordProblem.FixedAction
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.GrammarDifferences (read)
attribute [local instance] WNPlane.projectInstance
variable {U S G : Type} [Group G]

inductive Tag (U S : Type) where
  | forward (x : U) (marked : Bool)
  | leftGate (s : S)
  | backward (x : U)
  | rightGate (s : S)
deriving Fintype, DecidableEq

def stage : Tag U S→Fin 4
  | .forward _ _ => 0
  | .leftGate _ => 1
  | .backward _ => 2
  | .rightGate _ => 3

def marked : Tag U S→Nat
  | .forward _ b => if b then 1 else 0
  | _ => 0

def separator : Tag U S→Nat
  | .leftGate _ | .rightGate _ => 1
  | _ => 0

def evaluate (F : Subgroup G) (a : U→F) (e : S→G) : Tag U S→G
  | .forward x _ => a x
  | .leftGate s => e s
  | .backward x => ((a x : F):G)⁻¹
  | .rightGate s => (e s)⁻¹

def language (F : Subgroup G) (a : U→F) (e : S→G) : WellNestedMCFG.Language (Tag U S) :=
  {w | read (evaluate F a e) w=1 ∧ (w.map stage).Pairwise (·≤·)}

theorem grammar [Fintype U] [Fintype S] [Nonempty S] {e : S→G} (m : Marking e)
    (wp : IsWellNestedMCFL {w | read e w=1}) (F : Subgroup G) (a : U→F) :
    IsWellNestedMCFL (language F a e) := by
  classical
  let alphabet := (Finset.univ : Finset (Tag U S)).toList
  have spell (t : Tag U S) : ∃w : List S,w≠[] ∧ read e w=evaluate F a e t := by
    let first := Classical.choice (inferInstance : Nonempty S)
    obtain ⟨v,eq⟩ := m.generates ((e first)⁻¹*evaluate F a e t)
    refine ⟨first::v,by simp,?_⟩
    change e first*read e v=_
    simp [eq]
  have whole : IsWellNestedMCFL {w | MullerSchupp.GrammarDifferences.read (evaluate F a e) w=1} := WNPlane.pull_word_problem m alphabet (by simp [alphabet]) spell wp
  let sig (w : List (Tag U S)) := WellNestedWordProblem.BoundedSlices.summary (w.map stage)
  have cat (u u' v v' : List (Tag U S)) (left : sig u=sig u') (right : sig v=sig v') :
      sig (u++v)=sig (u'++v') := by
    simpa only [sig,List.map_append] using WellNestedWordProblem.BoundedSlices.summary_append _ _ _ _ left right
  simpa [language,sig,WellNestedWordProblem.BoundedSlices.summary] using WNPlane.regular_closed whole sig cat (fun s => s.2=true)

def getU : Tag U S→Option U | .forward x _ => some x | _ => none
def getL : Tag U S→Option S | .leftGate s => some s | _ => none
def getV : Tag U S→Option U | .backward x => some x | _ => none
def getR : Tag U S→Option S | .rightGate s => some s | _ => none

private theorem absent {A : Type} (f : Tag U S→Option A) (w : List (Tag U S)) (all : ∀t∈w,f t=none) :
    w.filterMap f=[] := List.filterMap_eq_nil_iff.mpr all

theorem four (F : Subgroup G) (a : U→F) (e : S→G) (w : List (Tag U S)) (ord : (w.map stage).Pairwise (·≤·)) :
    read (evaluate F a e) w=((WellNestedWordProblem.Exchange.Word.value a (w.filterMap getU):F):G)*
      WellNestedWordProblem.Exchange.Word.value e (w.filterMap getL)*
      ((WellNestedWordProblem.Exchange.Word.value (fun x => (a x)⁻¹) (w.filterMap getV):F):G)*
      WellNestedWordProblem.Exchange.Word.value (fun s => (e s)⁻¹) (w.filterMap getR) := by
  induction w with
  | nil => change (1:G)=_; simp [WellNestedWordProblem.Exchange.Word.value]
  | cons t w ih =>
    rw [List.map_cons,List.pairwise_cons] at ord
    have later (y : Tag U S) (hy : y∈w) := ord.1 (stage y) (List.mem_map_of_mem hy)
    have nu (h : 0<stage t) : w.filterMap getU=[] := by
      apply absent; intro y hy; have b := later y hy
      cases y <;> first | rfl | exact ((not_lt_of_ge b) h).elim
    have nl (h : 1<stage t) : w.filterMap getL=[] := by
      apply absent; intro y hy; have b := later y hy
      cases y <;> first | rfl | exact ((not_lt_of_ge b) h).elim
    have nv (h : 2<stage t) : w.filterMap getV=[] := by
      apply absent; intro y hy; have b := later y hy
      cases y <;> first | rfl | exact ((not_lt_of_ge b) h).elim
    change evaluate F a e t*MullerSchupp.GrammarDifferences.read (evaluate F a e) w=_
    rw [ih ord.2]
    let u : G := ((WellNestedWordProblem.Exchange.Word.value a (w.filterMap getU):F):G)
    let l := WellNestedWordProblem.Exchange.Word.value e (w.filterMap getL)
    let v : G := ((WellNestedWordProblem.Exchange.Word.value (fun x => (a x)⁻¹) (w.filterMap getV):F):G)
    let r := WellNestedWordProblem.Exchange.Word.value (fun s => (e s)⁻¹) (w.filterMap getR)
    have uone (h : 0<stage t) : u=1 := by simp [u,nu h,WellNestedWordProblem.Exchange.Word.value]
    have lone (h : 1<stage t) : l=1 := by simp [l,nl h,WellNestedWordProblem.Exchange.Word.value]
    have vone (h : 2<stage t) : v=1 := by simp [v,nv h,WellNestedWordProblem.Exchange.Word.value]
    cases t with
    | forward x b =>
      change (a x:G)*(u*l*v*r)=((a x:G)*u)*l*v*r
      simp [mul_assoc]
    | leftGate s =>
      change e s*(u*l*v*r)=u*(e s*l)*v*r
      rw [uone (by change (0:Fin 4)<1; decide)]
      simp [mul_assoc]
    | backward x =>
      change ((a x:F):G)⁻¹*(u*l*v*r)=u*l*(((a x:F):G)⁻¹*v)*r
      rw [uone (by change (0:Fin 4)<2; decide),lone (by change (1:Fin 4)<2; decide)]
      simp [mul_assoc]
    | rightGate s =>
      change (e s)⁻¹*(u*l*v*r)=u*l*v*((e s)⁻¹*r)
      rw [uone (by change (0:Fin 4)<3; decide),lone (by change (1:Fin 4)<3; decide),vone (by change (2:Fin 4)<3; decide)]
      simp

#print axioms grammar
#print axioms four
end WellNestedWordProblem.Quotient.TaggedGrammar

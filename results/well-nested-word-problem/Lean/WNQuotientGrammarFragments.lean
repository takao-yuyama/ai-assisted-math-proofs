import KanazawaSalvati.UniversalSemantics
import KanazawaSalvati.Contribution
import WNExchangeSourceMap

/-! Grammatical fragments with an arbitrary finite interface of open child
occurrences. Genuine productions compose them and any derivations with
the indicated boundary names may be plugged back into every port. -/
namespace WellNestedWordProblem.Quotient.GrammarFragments
open WellNestedMCFG
variable {N T : Type} {G : Grammar T N}

def Sound (G : Grammar T N) (ports : List N) (head : N) (ts : List (Term T)) : Prop :=
  ts.length=G.arity head ∧ ∀args : List (Tuple T),List.Forall₂ G.Derives ports args → G.Derives head (evalTerms args ts)

def lookup (kids : List (List (Term T))) (v : Variable) := (kids.getD v.1 []).getD v.2 []
def join (p : Rule T N) (kids : List (List (Term T))) := MCFG.replaceTerms (lookup kids) p.terms

theorem evaluate (p : Rule T N) (kids : List (List (Term T))) (args : List (Tuple T)) :
    evalTerms args (join p kids)=evalTerms (kids.map (evalTerms args)) p.terms := by
  apply MCFG.eval_replaceTerms
  intro v
  obtain ⟨i,j⟩ := v
  change ((kids.getD i []).getD j []).flatMap (evalSymbol args)=((kids.map (evalTerms args)).getD i []).getD j []
  rw [←MCFG.evalTerms_getD]
  cases hit : kids[i]? <;> simp [List.getD,hit,evalTerms]

theorem genuine (ports : List N) (p : Rule T N) (hp : p∈G.rules) (kids : List (List (Term T)))
    (openKids : List.Forall₂ (Sound G ports) p.body kids) : Sound G ports p.head (join p kids) := by
  refine ⟨(MCFG.replaceTerms_length ..).trans (G.valid p hp).1,?_⟩
  intro args typed
  rw [evaluate]
  apply Grammar.Derives.step p hp
  apply List.forall₂_map_right_iff.mpr
  exact openKids.imp (fun _ _ kid => kid.2 args typed)

theorem port (ports : List N) (i : Fin ports.length) : Sound G ports (ports.get i) (MCFG.variableTuple (G.arity (ports.get i)) i.val) := by
  refine ⟨by simp [MCFG.variableTuple],?_⟩
  intro args valid
  have bound : i.val < args.length := valid.length_eq ▸ i.isLt
  have child := List.Forall₂.get valid i.isLt bound
  have raw : G.Derives (ports.get i) (args.getD i.val []) := by rw [←List.getElem_eq_getD (l:=args) (h:=bound) []]; exact child
  rwa [MCFG.eval_variableTuple args _ _ raw.arity]

/-- The same parent rule composes symbolic children (all open variables
remain in its expansion) or closes one of them by recording its boundary. -/
theorem choose_children (ports : List N) (p : Rule T N) (hp : p∈G.rules) (kids : List (List (Term T)))
    (chosen : List.Forall₂ (fun A ts => Sound G ports A ts ∨
      ∃i : Fin ports.length,ports.get i=A ∧ ts=MCFG.variableTuple (G.arity A) i.val) p.body kids) :
    Sound G ports p.head (join p kids) := by
  apply genuine ports p hp
  exact chosen.imp (by
    intro A ts sel
    rcases sel with already|⟨i,rfl,rfl⟩
    · exact already
    · exact port ports i)

/-- Two compatible fragments can exchange all their own terminal strings,
while the receiver keeps its outside derivation and its original hole tuples. -/
theorem exchange {ports : List N} {A : N} {ts : List (Term T)} (donor : Sound G ports A ts)
    {w : Tuple T→List T} (outside : ∀u,G.Derives A u → w u∈G.language)
    {ys : List (Tuple T)} (receiver : List.Forall₂ G.Derives ports ys) :
    w (evalTerms ys ts)∈G.language := outside _ (donor.2 ys receiver)

#print axioms genuine
#print axioms exchange
end WellNestedWordProblem.Quotient.GrammarFragments

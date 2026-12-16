import WNQuotientGrammarFragments

/-! An open region owns its rule terminals and has a left-to-right list
of cut subtrees. Disjoint interfaces are concatenated at a production.
Every list of correctly typed fillings may replace its actual boundary. -/
namespace WellNestedWordProblem.Quotient.RegionInterfaces
open WellNestedMCFG WellNestedWordProblem.Quotient.GrammarFragments
variable {N T : Type} {G : Grammar T N}

def rename (offset width : Nat) (v : Variable) : Term T :=
  if v.1<width then [.inr (offset+v.1,v.2)] else []

def widen (offset width : Nat) (ts : List (Term T)) := MCFG.replaceTerms (rename offset width) ts

theorem eval_widen (args : List (Tuple T)) (o n : Nat) (ts : List (Term T)) :
    evalTerms args (widen o n ts)=evalTerms ((args.drop o).take n) ts := by
  apply MCFG.eval_replaceTerms
  intro ⟨i,j⟩
  by_cases h : i<n <;> simp [rename,h,evalSymbol,List.getD,List.getElem?_drop]

theorem widen_sound (pre ports post : List N) {A : N} {ts : List (Term T)} (h : Sound G ports A ts) :
    Sound G (pre++ports++post) A (widen pre.length ports.length ts) := by
  refine ⟨(MCFG.replaceTerms_length ..).trans h.1,?_⟩
  intro args typed
  rw [eval_widen]
  apply h.2
  simpa [List.append_assoc] using List.forall₂_take ports.length (List.forall₂_drop pre.length typed)

structure Piece (G : Grammar T N) where
  root : N
  ports : List N
  terms : List (Term T)
  fills : List (Tuple T)
  valid : List.Forall₂ G.Derives ports fills
  sound : Sound G ports root terms

def output (p : Piece G) := evalTerms p.fills p.terms
theorem derives (p : Piece G) : G.Derives p.root (output p) := p.sound.2 p.fills p.valid

def boundary (A : N) (w : Tuple T) (d : G.Derives A w) : Piece G :=
  ⟨A,[A],MCFG.variableTuple (G.arity A) 0,[w],.cons d .nil,port [A] ⟨0,by simp⟩⟩

@[simp] theorem output_boundary (A : N) (w : Tuple T) (d : G.Derives A w) :
    output (boundary A w d)=w := by
  simpa [output,boundary] using MCFG.eval_variableTuple [w] (G.arity A) 0 (by simpa using d.arity)

def entries (offset : Nat) : List (Piece G)→List (List (Term T))
  | [] => []
  | p::ps => widen offset p.ports.length p.terms::entries (offset+p.ports.length) ps

theorem entries_sound (ps : List (Piece G)) (pre post : List N) :
    List.Forall₂ (Sound G (pre++ps.flatMap Piece.ports++post)) (ps.map Piece.root) (entries pre.length ps) := by
  induction ps generalizing pre with
  | nil => exact .nil
  | cons p ps ih =>
    constructor
    · simpa [List.append_assoc] using widen_sound pre p.ports (ps.flatMap Piece.ports++post) p.sound
    · simpa [List.append_assoc] using ih (pre++p.ports)

theorem entries_eval (ps : List (Piece G)) (pre post : List (Tuple T)) :
    (entries pre.length ps).map (evalTerms (pre++ps.flatMap Piece.fills++post))=ps.map output := by
  induction ps generalizing pre with
  | nil => rfl
  | cons p ps ih =>
    simp only [entries,List.flatMap_cons,List.map_cons]
    rw [eval_widen,p.valid.length_eq]
    congr 1
    · simp [List.append_assoc,output]
    · simpa [List.append_assoc] using ih (pre++p.fills)

theorem fills_typed (ps : List (Piece G)) :
    List.Forall₂ G.Derives (ps.flatMap Piece.ports) (ps.flatMap Piece.fills) := by
  induction ps with
  | nil => exact .nil
  | cons p ps ih => exact List.rel_append p.valid ih

def combine (p : Rule T N) (member : p∈G.rules) (ps : List (Piece G)) (names : ps.map Piece.root=p.body) : Piece G where
  root := p.head
  ports := ps.flatMap Piece.ports
  fills := ps.flatMap Piece.fills
  terms := join p (entries 0 ps)
  valid := fills_typed ps
  sound := genuine _ p member _ (by simpa [←names] using entries_sound ps [] [])

theorem output_combine (p : Rule T N) (member : p∈G.rules) (ps : List (Piece G)) (names : ps.map Piece.root=p.body) :
    output (combine p member ps names)=evalTerms (ps.map output) p.terms := by
  change evalTerms (ps.flatMap Piece.fills) (join p (entries 0 ps))=_
  rw [evaluate]
  congr 1
  simpa using entries_eval ps [] []

#print axioms widen_sound
#print axioms output_combine
end WellNestedWordProblem.Quotient.RegionInterfaces

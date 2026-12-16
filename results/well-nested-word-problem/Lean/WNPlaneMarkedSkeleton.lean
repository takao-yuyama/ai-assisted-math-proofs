import WNBranchLiteralPositions
import WNBranchBlueStep

/-! The part between two terminals of a fixed insertion uses complete
red components and complete circular blue gaps. Prefix and suffix of the
outer word stay outside the skeleton. -/
namespace WNPlane.MarkedTemplate
open WellNestedMCFG Contexts WellNestedWordProblem.OrderedBranch Circular
variable {T N:Type}

abbrev Atom (T:Type) := (T⊕ℕ)⊕ℕ

def skeleton (rs:Tuple (T⊕ℕ)) : List ℕ→List (Atom T)
  | [] => []
  | [i] => (rs.getD i []).map Sum.inl
  | i::j::l => (rs.getD i []).map Sum.inl ++ Sum.inr i :: skeleton rs (j::l)

def readAt (r b:Tuple T) : Atom T→List T :=
  Sum.elim (block (fun t => [t]) r) (fun i => b.getD i [])

theorem word {Γ:Grammar T N} (wn:Γ.WellNested) {a O} (br:Branch Γ a O) (rs:Tuple (T⊕ℕ)) (r:Tuple T) :
    ∃pre post:List T,render O (plug rs r)=pre++(skeleton rs (List.range (Γ.arity a))).flatMap (readAt r (Circular.exterior O))++post := by
  let q := Circular.parse O.flatten
  let b := Circular.exterior O
  have full := WellNestedWordProblem.OrderedBranch.Literal.rendered (plug rs r) O.flatten
  have ord : q.afters.map Prod.fst=List.range (Γ.arity a) := (Circular.keys O.flatten).trans (branch_order wn br)
  have corder : (Circular.circle O.flatten).map Prod.fst=List.range (Γ.arity a) := (Circular.circle_keys O.flatten).trans (branch_order wn br)
  have side (p:ℕ×List T) (h:p∈Circular.trailing q.front q.afters) : b.getD p.1 []=p.2 := Circular.indexed corder p h
  have row (i:ℕ) : ((rs.getD i []).map Sum.inl).flatMap (readAt r b)=(plug rs r).getD i [] := by
    rw [List.flatMap_map]; exact (getD_map (List.flatMap (block (fun t => [t]) r)) rs i []).symm
  have build (l:List (ℕ×List T)) (ok:∀p∈Circular.trailing q.front l,b.getD p.1 []=p.2) :
      ∃suf,l.flatMap (WellNestedWordProblem.OrderedBranch.Literal.piece (plug rs r))=
        (skeleton rs (l.map Prod.fst)).flatMap (readAt r b)++suf := by
    induction l with
    | nil => exact ⟨[],rfl⟩
    | cons p rest ih =>
      cases rest with
      | nil =>
        refine ⟨p.2,?_⟩
        change ((plug rs r).getD p.1 []++p.2)++[]=_
        rw [List.append_nil]; exact congrArg (·++p.2) (row p.1).symm
      | cons p' l =>
        have first := ok p (List.mem_cons_self (a:=p) (l:=Circular.trailing q.front (p'::l)))
        obtain ⟨suf,cap⟩ := ih (fun t h => ok t (List.mem_cons_of_mem _ h))
        refine ⟨suf,?_⟩
        change ((plug rs r).getD p.1 []++p.2)++(p'::l).flatMap (WellNestedWordProblem.OrderedBranch.Literal.piece (plug rs r))=
          (((rs.getD p.1 []).map Sum.inl)++Sum.inr p.1::skeleton rs ((p'::l).map Prod.fst)).flatMap (readAt r b)++suf
        rw [cap,List.flatMap_append,row]
        change _=((plug rs r).getD p.1 []++(b.getD p.1 []++_))++_
        rw [first]; simp only [List.append_assoc,List.flatMap_def]
  obtain ⟨suf,cap⟩ := build _ side
  refine ⟨q.front,suf,?_⟩
  change O.flatten.flatMap _=_
  rw [full]
  change q.front++q.afters.flatMap _=_
  rw [cap,ord,List.append_assoc]

def letters : Atom T→Option T
  | .inl (.inl t) => some t
  | _ => none

theorem literals (rs:Tuple (T⊕ℕ)) (ls:List ℕ) :
    (skeleton rs ls).filterMap letters=(ls.flatMap (fun i => rs.getD i [])).filterMap Sum.getLeft? := by
  have one (l:List (T⊕ℕ)) : (l.map (Sum.inl (β:=ℕ))).filterMap letters=l.filterMap Sum.getLeft? := by
    induction l with | nil => rfl | cons t l ih => cases t with | inl t => exact congrArg (t::·) ih | inr i => exact ih
  induction ls with
  | nil => rfl
  | cons i tail ih =>
    cases tail with
    | nil => simpa [skeleton] using one (rs.getD i [])
    | cons j l =>
      rw [skeleton,List.filterMap_append,List.flatMap_cons,List.filterMap_append,one]
      exact congrArg (List.append _) ih

theorem all_literals (rs:Tuple (T⊕ℕ)) :
    (skeleton rs (List.range rs.length)).filterMap letters=rs.flatten.filterMap Sum.getLeft? := by
  rw [literals,List.flatMap_def,WellNestedWordProblem.MCFG.map_getD_range]

#print axioms word
#print axioms all_literals
end WNPlane.MarkedTemplate

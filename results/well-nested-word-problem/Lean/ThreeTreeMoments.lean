import ThreeTreeRows

/-! Signed and unsigned totals of the marks on the concrete event spellings. -/

namespace WellNestedWordProblem.ThreeTree
namespace Witness
open WellNestedWordProblem.ThreeTree.Scanner WellNestedWordProblem.ThreeTree.Grammar

def isum (l : List α) (f : α→Int) : Int := (l.map f).sum

@[simp] theorem isum_nil (f : α→Int) : isum [] f=0 := rfl
@[simp] theorem isum_cons (a : α) (l : List α) (f : α→Int) : isum (a::l) f=f a+isum l f := rfl

theorem isum_eq (l : List α) {f g : α→Int} (same : ∀x∈l,f x=g x) : isum l f=isum l g := by
  induction l with | nil => rfl | cons a l ih => simp [same a (by simp), ih (fun x hx => same x (by simp [hx]))]

theorem isum_append (l r : List α) (f : α→Int) : isum (l++r) f=isum l f+isum r f := by
  induction l with | nil => simp | cons a l ih => simp [ih,Int.add_assoc]

theorem isum_add (l : List α) (f g : α→Int) : isum l (fun x => f x+g x)=isum l f+isum l g := by
  induction l with | nil => simp | cons a l ih => simp [ih]; omega

theorem isum_neg (l : List α) (f : α→Int) : isum l (fun x => -(f x))= -(isum l f) := by
  induction l with | nil => simp | cons a l ih => simp [ih]; omega

theorem isum_nat (l : List α) (f : α→Nat) : isum l (fun x => (f x : Int))=(nsum l f : Int) := by
  induction l with | nil => simp | cons a l ih => simp [ih]

theorem run_plain (a : Letter) (l : List Bool) : (run a l).map Prod.fst=List.replicate l.length a := by
  simp [run,List.map_map,Function.comp_def,List.map_const']

theorem Row.plain {h N : Nat} {e : Event} {r : Row} (S : r.shaped h N e) : (r.tape e).map Prod.fst=spell h N e := by
  simp [Row.tape,spell,run_plain,S.1,S.2.1,S.2.2]

theorem count_empty (q : Int→Letter→Int) (x : Int) (a : Letter) (zero : ∀z, q z a=0) (l : List Bool) :
    counted q x (run a l)=0 := by
  induction l generalizing x with
  | nil => rfl
  | cons b l ih =>
    change (if b then q x a else 0)+counted q (x+shift a) (run a l)=0
    rw [zero, ih]; cases b <;> rfl

theorem count_still (q : Int→Letter→Int) (x : Int) (a : Letter) (flat : shift a=0) (l : List Bool) :
    counted q x (run a l) = (nsum l bit : Int)*q x a := by
  induction l with
  | nil => simp [run,counted]
  | cons b l ih =>
    change (if b then q x a else 0) + counted q (x+shift a) (run a l) = _
    rw [flat, Int.add_zero, ih]
    cases b <;> simp [bit,Int.add_mul]

def ignoresB (q : Int→Letter→Int) := ∀ x s, q x (.b s)=0

theorem Row.moment (q : Int→Letter→Int) (quiet : ignoresB q) {h N : Nat} {e : Event} {r : Row}
    (S : r.shaped h N e) : counted q 0 (r.tape e) = (nsum r.core bit : Int)*q (level h e) (unit e) := by
  rw [Row.tape, counted_append, counted_append, count_empty q _ _ (fun x => quiet x false),
    count_empty q _ _ (fun x => quiet x true), count_still q _ _ (unit_flat e)]
  simp [run_plain, height_rep, S.1, shift, sign]

theorem Rows.moment {h N w} (R : Rows h N w) (pn : 0<N) (q : Int→Letter→Int) (quiet : ignoresB q) :
    counted q 0 w = isum (testEvents h) (fun e => ((eventBlock R.row e).chosen : Int)*q (level h e) (unit e)) := by
  have total (l : List Event) (all : ∀e∈l,e∈testEvents h) :
      counted q 0 (l.flatMap (fun e => (R.row e).tape e)) =
      isum l (fun e => ((eventBlock R.row e).chosen : Int)*q (level h e) (unit e)) := by
    induction l with
    | nil => rfl
    | cons e l ih =>
      have seen := all e (by simp)
      have S := R.shaped e seen
      rw [List.flatMap_cons, counted_append, Row.plain S, spell_height, ih (fun x hx => all x (by simp [hx])),
        Row.moment _ quiet S, isum_cons, R.block_chosen pn seen]
  exact (congrArg (counted q 0) R.tape).symm.trans (total _ (fun _ he => he))

def markedCentral : Letter×Bool→Nat := fun (t,b) => bit b * isCentral t

theorem Row.marks (r : Row) (e : Event) : nsum (r.tape e) markedCentral =
    if e.kind=.central then nsum r.core bit else 0 := by
  have runMarks (l : List Bool) (t : Letter) : nsum (run t l) markedCentral = nsum l bit * isCentral t := by
    induction l with
    | nil => simp [run]
    | cons b l ih =>
      change bit b*isCentral t+nsum (run t l) markedCentral=_
      rw [ih,nsum_cons,Nat.add_mul]
  simp only [Row.tape, nsum_append, runMarks]
  cases e with | mk b v k => cases k <;> simp [unit,isCentral]

theorem tree_chosen (f : Event→Row) (b h : Nat) (v : Vertex) :
    nsum (events b h v) (fun e => if e.kind=.central then (eventBlock f e).chosen else 0) =
      (gates f b).selectedLeaves b h v := by
  induction h generalizing v with
  | zero => simp [events, Gates.selectedLeaves,gates,eventBlock]
  | succ h ih =>
    rw [events, nsum_flatMap, Gates.selectedLeaves]
    apply nsum_eq
    intro i _
    simp [nsum_append,ih]

theorem Rows.marks {h N w} (R : Rows h N w) (pn : 0<N) :
    nsum w markedCentral = (gates R.row 2).central 2 h + (gates R.row 3).central 3 h := by
  apply Eq.trans (congrArg (fun w => nsum w markedCentral) R.tape.symm)
  rw [nsum_flatMap]
  have convert (e : Event) (he : e∈testEvents h) :
      nsum ((R.row e).tape e) markedCentral = if e.kind=.central then (eventBlock R.row e).chosen else 0 := by
    rw [Row.marks, R.block_chosen pn he]
  rw [nsum_eq _ convert, testEvents, nsum_append, tree_chosen, tree_chosen]
  rfl

theorem Rows.central_score {h N w} (R : Rows h N w) (pn : 0<N) : counted center 0 w =
    ((gates R.row 2).central 2 h : Int) - ((gates R.row 3).central 3 h : Int) := by
  rw [R.moment pn center (by intro _ _; rfl), testEvents, isum_append]
  let m := fun e => if e.kind=.central then (eventBlock R.row e).chosen else 0
  have plus (e : Event) (he : e∈events 2 h []) :
      ((eventBlock R.row e).chosen : Int)*center (level h e) (unit e)=(m e : Int) := by
    have k := (position 2 h [] e he).1
    cases e with | mk b v dir => cases dir <;> simp_all [unit,center,sign,m]
  have minus (e : Event) (he : e∈events 3 h []) :
      ((eventBlock R.row e).chosen : Int)*center (level h e) (unit e)= -(m e : Int) := by
    have k := (position 3 h [] e he).1
    cases e with | mk b v dir => cases dir <;> simp_all [unit,center,sign,m]
  rw [isum_eq _ plus, isum_eq _ minus, isum_neg, isum_nat, isum_nat]
  change (↑(nsum (events 2 h []) _) : Int)+ -(↑(nsum (events 3 h []) _) : Int)=_
  rw [tree_chosen, tree_chosen]
  rfl

private theorem singled [DecidableEq α] (l : List α) (nd : l.Nodup) (a : α) (n : Int) :
    isum l (fun e => if e=a then n else 0)=if a∈l then n else 0 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    by_cases same : b=a
    · subst b; simp [ih tail, fresh]
    · have ne : a≠b := Ne.symm same
      simp [same,ne,ih tail]

theorem Rows.edge_score {h N w} (R : Rows h N w) (pn : 0<N) (b : Nat) (v : Vertex)
    (down : (⟨b,v,.down⟩ : Event)∈testEvents h) (up : (⟨b,v,.up⟩ : Event)∈testEvents h) :
    counted (edge (address h b v)) 0 w = (((gates R.row b).down v).chosen : Int) - (((gates R.row b).up v).chosen : Int) := by
  let d : Event := ⟨b,v,.down⟩
  let u : Event := ⟨b,v,.up⟩
  let cap := fun e => ((eventBlock R.row e).chosen : Int)
  let q := edge (address h b v)
  rw [R.moment pn q (by intro _ _; rfl)]
  have each (e : Event) (he : e∈testEvents h) :
      cap e * q (level h e) (unit e) = (if e=d then cap d else 0)+(if e=u then -(cap u) else 0) := by
    by_cases same : address h e.tree e.vertex=address h b v
    · have eqs := address_inj he down same
      obtain ⟨s,p,k⟩ := e
      change s=b ∧ p=v at eqs
      obtain ⟨rfl,rfl⟩ := eqs
      cases k <;> simp [d,u,q,level,unit,edge,sign]
    · have neD : e≠d := by intro eq; exact same (eq ▸ rfl)
      have neU : e≠u := by intro eq; exact same (eq ▸ rfl)
      obtain ⟨s,p,k⟩ := e
      change address h s p≠address h b v at same
      have diff : (address h s p : Int)≠(address h b v : Int) := by omega
      cases k <;> simp_all [unit,level,q,edge]
  change isum (testEvents h) (fun e => cap e*q (level h e) (unit e))=_
  rw [isum_eq _ each, isum_add, singled _ (test_distinct h), singled _ (test_distinct h),
    ite_eq_left down, ite_eq_left up]
  rfl

theorem marked_pick (c : Context Letter) (xs : WellNestedWordProblem.WellNestedInsertion.Tuple Letter) :
    nsum (painted c xs) markedCentral=markWeight isCentral c xs := by
  induction c with
  | nil => rfl
  | cons a c ih =>
    cases a with
    | inl t =>
      change bit false * isCentral t+nsum (painted c xs) markedCentral=markWeight isCentral c xs
      simpa [bit] using ih
    | inr j =>
      change nsum (((xs j).map (fun t => (t,true))) ++ painted c xs) markedCentral =
        nsum (xs j) isCentral+markWeight isCentral c xs
      rw [nsum_append, nsum_map, ih]
      congr 1; apply nsum_eq; intro t _; simp [markedCentral,bit]

end Witness
end WellNestedWordProblem.ThreeTree

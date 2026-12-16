import WNBranchBlueTemplate

/-! The actual child gaps are obtained by reading the finite blue-edge
template at the parent gaps. The circular cut may cross the first row. -/
namespace WellNestedWordProblem.OrderedBranch.Circular
variable {T I J : Type}

def unroll (rows : I→List (T⊕J)) (l : List (I×List T)) :=
  l.flatMap (fun p => rows p.1 ++ p.2.map Sum.inl)

def fill (rows : I→List (T⊕J)) : T⊕I→List (T⊕J) := Sum.elim (fun t => [.inl t]) rows

theorem unroll_parse (rows : I→List (T⊕J)) (w : List (T⊕I)) :
    w.flatMap (fill rows)=(parse w).front.map Sum.inl ++ unroll rows (parse w).afters := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    cases s with
    | inl t => exact congrArg (Sum.inl t::·) ih
    | inr j =>
      change rows j++w.flatMap (fill rows)=(rows j++(parse w).front.map Sum.inl)++unroll rows (parse w).afters
      rw [ih,List.append_assoc]

theorem unroll_trailing (rows : I→List (T⊕J)) (p : List T) {l : List (I×List T)} (ne : l≠[]) :
    unroll rows (trailing p l)=unroll rows l++p.map Sum.inl := by
  induction l with
  | nil => exact (ne rfl).elim
  | cons x l ih => cases l with
    | nil => simp [trailing,unroll,List.append_assoc]
    | cons y l =>
      change (rows x.1++x.2.map Sum.inl)++unroll rows (trailing p (y::l))=_ 
      rw [ih (by simp)]
      simp [unroll,List.append_assoc]

def assignment (g : I→List T) : T⊕I→List T := Sum.elim (fun t => [t]) g

theorem read_lift (g : I→List T) (w : List (T⊕J)) :
    (w.map (liftLetter (I:=I))).flatMap (readSymbol (assignment g))=w := by
  induction w with
  | nil => rfl
  | cons x w ih => cases x <;> exact congrArg (_::·) ih

theorem read_template (rows : I→List (T⊕J)) (g : I→List T) (l : List (I×List T))
    (correct : ∀p∈l,g p.1=p.2) :
    (templateWord rows (l.map Prod.fst)).flatMap (readSymbol (assignment g))=unroll rows l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    change ((_++[_])++templateWord rows (l.map Prod.fst)).flatMap _=(rows p.1++p.2.map Sum.inl)++_
    rw [List.flatMap_append,List.flatMap_append,read_lift,ih (fun a ha => correct a (List.mem_cons_of_mem _ ha))]
    have eq := correct p (List.mem_cons_self)
    simp [readSymbol,assignment,eq,unroll,List.flatMap_def]

theorem plug_circular (rows : I→List (T⊕J)) (outer : List (T⊕I))
    (live : (parse outer).afters≠[]) (g : I→List T) (correct : ∀p∈circle outer,g p.1=p.2) :
    circle (outer.flatMap (fill rows))=
      (circle (templateWord rows ((circle outer).map Prod.fst))).map (readPair (assignment g)) := by
  rw [←circle_read,read_template rows g (circle outer) correct,unroll_parse,rotate_terminal_prefix]
  exact congrArg circle (unroll_trailing rows (parse outer).front live).symm

theorem choose_assignment (l : List (I×List T)) (nd : (l.map Prod.fst).Nodup) :
    ∃g : I→List T,∀p∈l,g p.1=p.2 := by
  classical
  induction l with
  | nil => exact ⟨fun _ => [],by simp⟩
  | cons p l ih =>
    have both := List.nodup_cons.mp nd
    obtain ⟨g,ok⟩ := ih both.2
    refine ⟨fun i => if i=p.1 then p.2 else g i,?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl|rest
    · simp
    · have ne : q.1≠p.1 := fun eq => both.1 (eq ▸ List.mem_map.mpr ⟨q,rest,rfl⟩)
      simp [ne,ok q rest]

#print axioms plug_circular
#print axioms choose_assignment
end WellNestedWordProblem.OrderedBranch.Circular

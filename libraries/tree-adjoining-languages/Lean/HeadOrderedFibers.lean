import HeadFiniteFibers
import InterchangeOccurrences

/-! The actual intersection with ordinary letters followed by copies of
one distinguished letter. The letter is a fresh copy of a source terminal. -/
namespace TreeAdjoiningLanguages.HeadOrderedFibers

open MullerSchupp.HeadSimulation
variable {N T : Type}

inductive Shape where | empty | letters | copies | both | bad deriving DecidableEq

def join : Shape → Shape → Shape
  | .empty,b => b
  | a,.empty => a
  | .letters,.letters => .letters
  | .copies,.copies => .copies
  | .letters,.copies | .letters,.both | .both,.copies => .both
  | _,_ => .bad

@[simp] theorem join_empty (s : Shape) : join s .empty=s := by cases s <;> rfl
theorem associative (a b c : Shape) : join (join a b) c=join a (join b c) := by
  cases a <;> cases b <;> cases c <;> rfl

def kind : Option T → Shape | none => .copies | some _ => .letters

def shape : List (Option T) → Shape
  | [] => .empty
  | a::w => join (kind a) (shape w)

@[simp] theorem shape_append (u v : List (Option T)) : shape (u++v)=join (shape u) (shape v) := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [shape,ih,associative]

def Ordered (w : List (Option T)) := ∃ u : List T, ∃ n : Nat, w=u.map some ++ List.replicate n none

theorem ordered_of_shape (w : List (Option T)) : shape w ≠ .bad → Ordered w := by
  have statement (xs : List (Option T)) : (shape xs≠.bad → Ordered xs) ∧
      (shape xs=.empty ∨ shape xs=.copies → ∃ n, xs=List.replicate n none) := by
    induction xs with
    | nil => exact ⟨fun _ => ⟨[],0,rfl⟩,fun _ => ⟨0,rfl⟩⟩
    | cons a xs ih =>
      cases a with
      | some a =>
        constructor
        · intro ok
          have prior : shape xs ≠ .bad := fun bad => ok (by simp [shape,kind,bad,join])
          obtain ⟨u,n,eq⟩ := ih.1 prior
          exact ⟨a::u,n,by simp [eq]⟩
        · intro impossible
          cases hs : shape xs <;> simp [shape,kind,join,hs] at impossible
      | none =>
        have follow (ok : shape (none::xs) ≠ .bad) : shape xs=.empty ∨ shape xs=.copies := by
          cases hs : shape xs <;> simp [shape,hs,kind,join] at *
        constructor
        · intro ok
          obtain ⟨n,eq⟩ := ih.2 (follow ok)
          exact ⟨[],n+1,by simp [eq,List.replicate_succ]⟩
        · intro good
          have ok : shape (none::xs)≠.bad := by rcases good with eq | eq <;> rw [eq] <;> decide
          obtain ⟨n,eq⟩ := ih.2 (follow ok); exact ⟨n+1,by simp [eq,List.replicate_succ]⟩
  exact (statement w).1

theorem shape_ordered (u : List T) (n : Nat) :
    shape (u.map some ++ List.replicate n none) ≠ .bad := by
  have left : ∀ xs : List T, shape (xs.map some)=.empty ∨ shape (xs.map some)=.letters := by
    intro xs; induction xs with
    | nil => exact Or.inl rfl
    | cons x xs ih => rcases ih with e | e <;> simp [shape,kind,e,join]
  have right : ∀ n : Nat, shape (List.replicate n (none : Option T))=.empty ∨
      shape (List.replicate n (none : Option T))=.copies := by
    intro n; induction n with
    | zero => exact Or.inl rfl
    | succ n ih => rcases ih with e | e <;> simp [shape,kind,e,join,List.replicate_succ]
  rcases left u with eu | eu <;> rcases right n with en | en <;> simp [eu,en,join]

structure Label (N : Type) where
  name : N
  one : Shape
  two : Shape

def annotate (h : HeadRules N (Option T)) : HeadRules (Label N) (Option T) where
  terminal A a b := h.terminal A.name a b ∧ shape a.toList=A.one ∧ shape b.toList=A.two
  left A B C := h.left A.name B.name C.name ∧ A.one=join (join B.one B.two) C.one ∧ A.two=C.two
  right A B C := h.right A.name B.name C.name ∧ A.one=B.one ∧ A.two=join B.two (join C.one C.two)
  wrap A B C := h.wrap A.name B.name C.name ∧ A.one=join B.one C.one ∧ A.two=join C.two B.two

theorem introduce {h : HeadRules N (Option T)} {A u v} (tree : Head h A u v) :
    Head (annotate h) ⟨A,shape u,shape v⟩ u v := by
  induction tree with
  | terminal r => exact .terminal ⟨r,rfl,rfl⟩
  | @left A B C u v x y r _ _ ib ic =>
    exact .left (B := ⟨B,shape u,shape v⟩) (C := ⟨C,shape x,shape y⟩) ⟨r,by simp only [shape_append],rfl⟩ ib ic
  | @right A B C u v x y r _ _ ib ic =>
    exact .right (B := ⟨B,shape u,shape v⟩) (C := ⟨C,shape x,shape y⟩) ⟨r,rfl,by simp only [shape_append]⟩ ib ic
  | wrap r _ _ ib ic => exact .wrap ⟨r,by simp,by simp⟩ ib ic

theorem eliminate {h : HeadRules N (Option T)} {A u v} (tree : Head (annotate h) A u v) :
    Head h A.name u v ∧ shape u=A.one ∧ shape v=A.two := by
  induction tree with
  | terminal r => exact ⟨.terminal r.1,r.2⟩
  | left r _ _ ib ic => exact ⟨.left r.1 ib.1 ic.1,by simp only [shape_append,ib.2.1,ib.2.2,ic.2.1,r.2.1],ic.2.2.trans r.2.2.symm⟩
  | right r _ _ ib ic => exact ⟨.right r.1 ib.1 ic.1,ib.2.1.trans r.2.1.symm,by simp [ib.2.2,ic.2.1,ic.2.2,r.2.2]⟩
  | wrap r _ _ ib ic => exact ⟨.wrap r.1 ib.1 ic.1,by simp [ib.2.1,ic.2.1,r.2.1],by simp [ib.2.2,ic.2.2,r.2.2]⟩

def untag (copy : T) : Option T → T | none => copy | some a => a

def decorated (h : HeadRules N T) (copy : T) := annotate (TreeAdjoiningLanguages.InterchangeOccurrences.preimage h (untag copy))

def accepts (start : N) (A : Label N) := A.name=start ∧ join A.one A.two≠.bad

def Generates (h : HeadRules N T) (start : N) (w : List T) := ∃ u v, Head h start u v ∧ u++v=w

theorem decorated_exact (h : HeadRules N T) (start : N) (copy : T) (w : List (Option T)) :
    (∃ A u v, accepts start A ∧ Head (decorated h copy) A u v ∧ u++v=w) ↔
    Generates h start (w.map (untag copy)) ∧ Ordered w := by
  constructor
  · rintro ⟨A,u,v,⟨name,good⟩,d,rfl⟩
    obtain ⟨bare,eu,ev⟩ := eliminate d
    exact ⟨⟨_,_,name ▸ TreeAdjoiningLanguages.InterchangeOccurrences.project_head bare,(List.map_append).symm⟩,
      ordered_of_shape _ (by simpa only [shape_append,eu,ev] using good)⟩
  · rintro ⟨⟨x,y,tree,eq⟩,⟨w₀,n,form⟩⟩
    obtain ⟨u,v,full,eu,ev⟩ := List.map_eq_append_iff.mp eq.symm
    refine ⟨⟨start,shape u,shape v⟩,u,v,⟨rfl,?_⟩,introduce (TreeAdjoiningLanguages.InterchangeOccurrences.lift_head _ tree eu ev),full.symm⟩
    change join (shape u) (shape v)≠.bad
    rw [← shape_append,← full,form]; exact shape_ordered w₀ n

def labels (ns : List N) : List (Label N) :=
  let states : List Shape := [.empty,.letters,.copies,.both,.bad]
  ns.flatMap fun n => states.flatMap fun u => states.map fun v => ⟨n,u,v⟩

theorem all_labels (ns : List N) (all : ∀ n, n ∈ ns) (A : Label N) : A ∈ labels ns := by
  have allStates (s : Shape) : s ∈ [.empty,.letters,.copies,.both,.bad] := by cases s <;> simp
  exact List.mem_flatMap.mpr ⟨A.name,all _,List.mem_flatMap.mpr ⟨A.one,allStates _,List.mem_map.mpr ⟨A.two,allStates _,rfl⟩⟩⟩

end TreeAdjoiningLanguages.HeadOrderedFibers

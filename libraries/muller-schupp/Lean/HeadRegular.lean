import GrammarDifferences

/-! Intersection with a finite automaton. Four states record the endpoints
of the two components. A new root checks the concatenation. -/
namespace MullerSchupp.HeadRegular
open MullerSchupp.HeadSimulation MullerSchupp.GrammarDifferences
variable {Q N T : Type}

structure DFA (Q T : Type) where
  step : Q → T → Q
  initial : Q
  accept : Q → Prop

def DFA.run (d : DFA Q T) (q : Q) (w : List T) := w.foldl d.step q
@[simp] theorem DFA.run_append (d : DFA Q T) (q : Q) (u v : List T) :
    d.run q (u++v) = d.run (d.run q u) v := List.foldl_append

inductive Name (N Q : Type) where
  | tag (A : N) (i j k l : Q)
  | root | empty
  deriving DecidableEq

variable (h : HeadRules N T) (start : N) (d : DFA Q T)
inductive Leaf (h : HeadRules N T) (d : DFA Q T) : Name N Q → Option T → Option T → Prop where
  | node (rule : h.terminal A a b) : Leaf h d (.tag A i (d.run i a.toList) k (d.run k b.toList)) a b
  | empty : Leaf h d .empty none none
inductive Left (h : HeadRules N T) (start : N) (d : DFA Q T) : Name N Q → Name N Q → Name N Q → Prop where
  | node (rule : h.left A B C) : Left h start d (.tag A i j k l) (.tag B i p p q) (.tag C q j k l)
  | root (finish : d.accept l) : Left h start d .root (.tag start d.initial j j l) .empty
inductive Right (h : HeadRules N T) : Name N Q → Name N Q → Name N Q → Prop where
  | node (rule : h.right A B C) : Right h (.tag A i j k l) (.tag B i j k p) (.tag C p q q l)
inductive Wrap (h : HeadRules N T) : Name N Q → Name N Q → Name N Q → Prop where
  | node (rule : h.wrap A B C) : Wrap h (.tag A i j k l) (.tag B i p q l) (.tag C p j k q)

def product : HeadRules (Name N Q) T := ⟨Leaf h d,Left h start d,Right h,Wrap h⟩
def Accepted (h : HeadRules N T) (A : N) (w : List T) := ∃ u v, Head h A u v ∧ u++v=w

private def Meaning : Name N Q → List T → List T → Prop
  | .tag A i j k l, u,v => Head h A u v ∧ d.run i u = j ∧ d.run k v = l
  | .empty, u,v => u=[] ∧ v=[]
  | .root, u,v => Accepted h start u ∧ d.accept (d.run d.initial u) ∧ v=[]

private theorem sound {A : Name N Q} {u v : List T} (tree : Head (product h start d) A u v) :
    Meaning h start d A u v := by
  induction tree with
  | terminal r =>
    cases r with
    | empty => exact ⟨rfl,rfl⟩
    | node r => exact ⟨.terminal r,rfl,rfl⟩
  | left r _ _ ih jh =>
    cases r with
    | node r =>
      obtain ⟨b,bu,bv⟩ := ih; obtain ⟨c,cx,cy⟩ := jh
      exact ⟨.left r b c,by simp [bu,bv,cx],cy⟩
    | root finish =>
      obtain ⟨b,bu,bv⟩ := ih; obtain ⟨rfl,rfl⟩ := jh
      exact ⟨⟨_,_,b,by simp⟩,by simpa [bu,bv] using finish,rfl⟩
  | right r _ _ ih jh =>
    cases r with
    | node r =>
      obtain ⟨b,bu,bv⟩ := ih; obtain ⟨c,cx,cy⟩ := jh
      exact ⟨.right r b c,bu,by simp [bv,cx,cy]⟩
  | wrap r _ _ ih jh =>
    cases r with
    | node r =>
      obtain ⟨b,bu,bv⟩ := ih; obtain ⟨c,cx,cy⟩ := jh
      exact ⟨.wrap r b c,by simp [bu,cx],by simp [cy,bv]⟩

theorem tag_tree {A : N} {u v : List T} (tree : Head h A u v) (i k : Q) :
    Head (product h start d) (.tag A i (d.run i u) k (d.run k v)) u v := by
  induction tree generalizing i k with
  | terminal r => exact .terminal (Leaf.node r)
  | @left _ _ _ u v x y r _ _ ih jh =>
    simp only [DFA.run_append]
    exact .left (Left.node r) (ih i (d.run i u)) (jh (d.run (d.run i u) v) k)
  | @right _ _ _ u v x y r _ _ ih jh =>
    simp only [DFA.run_append]
    exact .right (Right.node r) (ih i k) (jh (d.run k v) (d.run (d.run k v) x))
  | @wrap _ _ _ u v x y r _ _ ih jh =>
    simp only [DFA.run_append]
    exact .wrap (Wrap.node r) (ih i (d.run k y)) (jh (d.run i u) k)

theorem root_exact (w : List T) : Accepted (product h start d) .root w ↔
    Accepted h start w ∧ d.accept (d.run d.initial w) := by
  constructor
  · rintro ⟨u,v,t,rfl⟩
    obtain ⟨ha,hd,rfl⟩ := sound h start d t
    simpa using And.intro ha hd
  · rintro ⟨⟨u,v,t,rfl⟩,ok⟩
    have left := tag_tree h start d t d.initial (d.run d.initial u)
    have full := Head.left (h := product h start d) (Left.root (by simpa using ok)) left
      (Head.terminal (h := product h start d) Leaf.empty)
    exact ⟨_,_,full,by simp⟩

def names (vs : List N) (qs : List Q) : List (Name N Q) :=
  .root :: .empty :: vs.flatMap (fun A => qs.flatMap (fun i => qs.flatMap (fun j =>
    qs.flatMap (fun k => qs.map fun l => .tag A i j k l))))

theorem names_cover (vs : List N) (qs : List Q) (hv : ∀ A, A ∈ vs) (hq : ∀ q, q ∈ qs) :
    ∀ a, a ∈ names vs qs := by
  intro a
  cases a with
  | root => simp [names]
  | empty => simp [names]
  | tag A i j k l =>
    simp only [names,List.mem_cons,List.mem_flatMap,List.mem_map]
    exact Or.inr (Or.inr ⟨A,hv _,i,hq _,j,hq _,k,hq _,l,hq _,rfl⟩)

private def allProductions (vs : List N) (ts : List T) : List (Production N T) :=
  let os := none :: ts.map some
  let binaries (f : N → N → N → Production N T) :=
    vs.flatMap fun A => vs.flatMap fun B => vs.map (f A B)
  (vs.flatMap fun A => os.flatMap fun a => os.map (Production.term A a)) ++
    binaries .left ++ binaries .right ++ binaries .wrap

private theorem production_cover (vs : List N) (ts : List T) (hv : ∀ A, A ∈ vs)
    (ht : ∀ t, t ∈ ts) (r : Production N T) : r ∈ allProductions vs ts := by
  have opt (o : Option T) : o ∈ none :: ts.map some := by cases o <;> simp [ht]
  cases r with
  | term A a b =>
    simp only [allProductions,List.mem_append,List.mem_flatMap,List.mem_map]
    exact Or.inl (Or.inl (Or.inl ⟨A,hv _,a,opt _,b,opt _,rfl⟩))
  | left A B C =>
    simp only [allProductions,List.mem_append,List.mem_flatMap,List.mem_map]
    exact Or.inl (Or.inl (Or.inr ⟨A,hv _,B,hv _,C,hv _,rfl⟩))
  | right A B C =>
    simp only [allProductions,List.mem_append,List.mem_flatMap,List.mem_map]
    exact Or.inl (Or.inr ⟨A,hv _,B,hv _,C,hv _,rfl⟩)
  | wrap A B C =>
    simp only [allProductions,List.mem_append,List.mem_flatMap,List.mem_map]
    exact Or.inr ⟨A,hv _,B,hv _,C,hv _,rfl⟩

noncomputable def bookOfFinite (h : HeadRules N T) (vs : List N) (hv : ∀ A, A ∈ vs)
    (ts : List T) (ht : ∀ t, t ∈ ts) : FiniteRules h := by
  classical
  exact ⟨(allProductions vs ts).filter (fun r => decide (r.Valid h)),
    fun r => by simp [production_cover vs ts hv ht r]⟩

end MullerSchupp.HeadRegular

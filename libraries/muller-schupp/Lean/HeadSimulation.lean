import Std

/-! Conditional completeness of the finite-atom simulation of a head grammar.
Local certificates below concern values and finite graph edges, never membership
in the target grammar. Neither decidability of the group nor an effective
procedure to find the certificates is required. -/

namespace MullerSchupp.HeadSimulation

abbrev Word (T : Type) := List T

structure Evaluation (T G : Type) where
  one : G
  mul : G → G → G
  value : Word T → G
  empty : value [] = one
  append (u v : Word T) : value (u ++ v) = mul (value u) (value v)

structure HeadRules (N T : Type) where
  terminal : N → Option T → Option T → Prop
  left : N → N → N → Prop
  right : N → N → N → Prop
  wrap : N → N → N → Prop

inductive Head {N T : Type} (h : HeadRules N T) : N → Word T → Word T → Prop where
  | terminal (rule : h.terminal A a b) : Head h A a.toList b.toList
  | left (rule : h.left A B C) (b : Head h B u v) (c : Head h C x y) :
      Head h A ((u ++ v) ++ x) y
  | right (rule : h.right A B C) (b : Head h B u v) (c : Head h C x y) :
      Head h A u (v ++ (x ++ y))
  | wrap (rule : h.wrap A B C) (b : Head h B u v) (c : Head h C x y) :
      Head h A (u ++ x) (y ++ v)

/-- Q will be a finite type of states, including the intermediate cosets. -/
structure Table (G Q : Type) where
  atoms : List G
  edge : Q → G → Q → Prop

inductive Item (G Q : Type) where
  | atom (g : G)
  | path (p q : Q) (product : G)

/-- A path item remembers the product of its atom labels. It is the semantics
of a checked path right-hand side, not an additional ordinary CFG symbol. -/
inductive Builds {T G Q : Type} (e : Evaluation T G) (tab : Table G Q) :
    Item G Q → Word T → Prop where
  | empty : Builds e tab (.atom e.one) []
  | letter (x : T) : Builds e tab (.atom (e.value [x])) [x]
  | two (x : Builds e tab (.atom a) u) (y : Builds e tab (.atom b) v)
      (known : e.mul a b ∈ tab.atoms) :
      Builds e tab (.atom (e.mul a b)) (u ++ v)
  | three (x : Builds e tab (.atom a) u) (y : Builds e tab (.atom b) v)
      (z : Builds e tab (.atom c) w) (known : e.mul (e.mul a b) c ∈ tab.atoms) :
      Builds e tab (.atom (e.mul (e.mul a b) c)) ((u ++ v) ++ w)
  | edge (arrow : tab.edge p a q) (word : Builds e tab (.atom a) u) :
      Builds e tab (.path p q a) u
  | join (left : Builds e tab (.path p q a) u) (right : Builds e tab (.path q r b) v) :
      Builds e tab (.path p r (e.mul a b)) (u ++ v)
  | finish (path : Builds e tab (.path p q a) u) (known : a ∈ tab.atoms) :
      Builds e tab (.atom a) u

def Item.result {G Q : Type} : Item G Q → G
  | .atom g | .path _ _ g => g

theorem builds_sound {T G Q : Type} {e : Evaluation T G} {tab : Table G Q}
    {item : Item G Q} {w : Word T} (d : Builds e tab item w) : e.value w = item.result := by
  induction d with
  | empty => exact e.empty
  | letter => rfl
  | two _ _ _ ih jh => simp only [Item.result] at *; rw [e.append, ih, jh]
  | three _ _ _ _ ih jh kh => simp only [Item.result] at *; rw [e.append, e.append, ih, jh, kh]
  | edge _ _ ih => exact ih
  | join _ _ ih jh => simp only [Item.result] at *; rw [e.append, ih, jh]
  | finish _ _ ih => exact ih

inductive Slot (Q : Type) where
  | unused
  | atom
  | path (p q : Q)

inductive Mode (Q : Type) where
  | finiteValues
  | finiteGaps
  | coordinates (p q r s : Q)

def Mode.first {Q : Type} : Mode Q → Slot Q
  | .finiteValues => .atom
  | .finiteGaps => .unused
  | .coordinates p q _ _ => .path p q

def Mode.second {Q : Type} : Mode Q → Slot Q
  | .finiteValues => .atom
  | .finiteGaps => .unused
  | .coordinates _ _ r s => .path r s

variable {T G Q N : Type}

def Ready (e : Evaluation T G) (tab : Table G Q) (place : Slot Q) (word : Word T) : Prop :=
  match place with
  | .unused => True
  | .atom => Builds e tab (.atom (e.value word)) word
  | .path p q => Builds e tab (.path p q (e.value word)) word

/-- Local information for using one constituent at a specified position. -/
def Fits (tab : Table G Q) (source target : Slot Q) (a : G) : Prop :=
  match source, target with
  | _, .unused => True
  | .atom, .atom => True
  | .atom, .path p q => tab.edge p a q
  | .path p q, .path r s => p = r ∧ q = s
  | _, _ => False

def FitsTwo (e : Evaluation T G) (tab : Table G Q) (x y target : Slot Q) (a b : G) : Prop :=
  match target with
  | .unused => True
  | .atom => x = .atom ∧ y = .atom ∧ e.mul a b ∈ tab.atoms
  | .path p r => ∃ q, Fits tab x (.path p q) a ∧ Fits tab y (.path q r) b

private theorem place_one {e : Evaluation T G} {tab : Table G Q} {x target : Slot Q}
    {u : Word T} (ready : Ready e tab x u) (fit : Fits tab x target (e.value u)) :
    Ready e tab target u := by
  cases target with
  | unused => trivial
  | atom =>
    cases x with
    | unused | path => exact False.elim fit
    | atom => exact ready
  | path p q =>
    cases x with
    | unused => exact False.elim fit
    | atom => exact Builds.edge fit ready
    | path i j =>
      obtain ⟨rfl, rfl⟩ := fit
      exact ready

private theorem place_two {e : Evaluation T G} {tab : Table G Q} {x y target : Slot Q}
    {u v : Word T} (left : Ready e tab x u) (right : Ready e tab y v)
    (fit : FitsTwo e tab x y target (e.value u) (e.value v)) :
    Ready e tab target (u ++ v) := by
  cases target with
  | unused => trivial
  | atom =>
    obtain ⟨rfl, rfl, known⟩ := fit
    change Builds e tab (.atom _) _
    rw [e.append]
    exact Builds.two left right known
  | path p r =>
    obtain ⟨q, first, second⟩ := fit
    change Builds e tab (.path _ _ _) _
    rw [e.append]
    exact Builds.join (place_one left first) (place_one right second)

structure Plan (N G Q : Type) where
  mode : N → Mode Q
  gaps : N → List G
  result : N → G → G

/-- Values and states, as opposed to generated words. The certificates for
layout are local to a single rule. A flattened child uses gap one. -/
structure Certificates (e : Evaluation T G) (h : HeadRules N T) (tab : Table G Q)
    (plan : Plan N G Q) where
  knownResult : ∀ {A t}, t ∈ plan.gaps A → plan.result A t ∈ tab.atoms
  valueResult : ∀ {A u v t}, Head h A u v → t ∈ plan.gaps A →
    e.mul (e.mul (e.value u) t) (e.value v) = plan.result A t
  bridge : ∀ {A p q r s t}, plan.mode A = .coordinates p q r s → t ∈ plan.gaps A →
    tab.edge q t r
  terminal : ∀ {A a b}, h.terminal A a b →
    Fits tab .atom (plan.mode A).first (e.value a.toList) ∧
    Fits tab .atom (plan.mode A).second (e.value b.toList)
  left : ∀ {A B C u v x y}, h.left A B C → Head h B u v → Head h C x y →
    e.one ∈ plan.gaps B ∧
    FitsTwo e tab .atom (plan.mode C).first (plan.mode A).first (e.value (u ++ v)) (e.value x) ∧
    Fits tab (plan.mode C).second (plan.mode A).second (e.value y) ∧
    (plan.mode A = .finiteGaps → ∀ t ∈ plan.gaps A, t ∈ plan.gaps C)
  right : ∀ {A B C u v x y}, h.right A B C → Head h B u v → Head h C x y →
    e.one ∈ plan.gaps C ∧
    Fits tab (plan.mode B).first (plan.mode A).first (e.value u) ∧
    FitsTwo e tab (plan.mode B).second .atom (plan.mode A).second (e.value v) (e.value (x ++ y)) ∧
    (plan.mode A = .finiteGaps → ∀ t ∈ plan.gaps A, t ∈ plan.gaps B)
  wrap : ∀ {A B C u v x y}, h.wrap A B C → Head h B u v → Head h C x y →
    FitsTwo e tab (plan.mode B).first (plan.mode C).first (plan.mode A).first (e.value u) (e.value x) ∧
    FitsTwo e tab (plan.mode C).second (plan.mode B).second (plan.mode A).second (e.value y) (e.value v) ∧
    (plan.mode A = .finiteGaps → ∀ t ∈ plan.gaps A,
       t ∈ plan.gaps C ∧ plan.result C t ∈ plan.gaps B)



variable {e : Evaluation T G} {h : HeadRules N T} {tab : Table G Q} {plan : Plan N G Q}

def Plug (e : Evaluation T G) (tab : Table G Q) (plan : Plan N G Q)
    (A : N) (u v : Word T) : Prop :=
  ∀ t ∈ plan.gaps A, ∀ w, Builds e tab (.atom t) w →
    Builds e tab (.atom (plan.result A t)) ((u ++ w) ++ v)

private theorem as_atom {a : G} {w : Word T} (built : Builds e tab (.atom a) w) :
    Ready e tab .atom w := by
  change Builds e tab (.atom (e.value w)) w
  rw [builds_sound built]
  exact built

private theorem leaf_atom (o : Option T) : Ready e tab .atom o.toList := by
  cases o with
  | none => exact as_atom (Builds.empty (tab := tab) (e := e))
  | some x => exact as_atom (Builds.letter (tab := tab) (e := e) x)

private theorem flatten_pair {A : N} {u v : Word T}
    (plug : Plug e tab plan A u v) (requested : e.one ∈ plan.gaps A) :
    Ready e tab .atom (u ++ v) := by
  exact as_atom (by simpa using plug e.one requested [] Builds.empty)

private theorem full_value (cert : Certificates e h tab plan) {A : N} {u v w : Word T}
    {t : G} (d : Head h A u v) (req : t ∈ plan.gaps A) (middle : Builds e tab (.atom t) w) :
    e.value ((u ++ w) ++ v) = plan.result A t := by
  rw [e.append, e.append, builds_sound middle]
  exact cert.valueResult d req

private theorem concat_to {a b target : G} {u v : Word T}
    (l : Builds e tab (.atom a) u) (r : Builds e tab (.atom b) v)
    (eq : e.value (u ++ v) = target) (known : target ∈ tab.atoms) :
    Builds e tab (.atom target) (u ++ v) := by
  rw [e.append, builds_sound l, builds_sound r] at eq
  change e.mul a b = target at eq
  subst target
  exact Builds.two l r known

private theorem triple_to {a b c target : G} {u v w : Word T}
    (l : Builds e tab (.atom a) u) (m : Builds e tab (.atom b) v)
    (r : Builds e tab (.atom c) w) (eq : e.value ((u ++ v) ++ w) = target)
    (known : target ∈ tab.atoms) : Builds e tab (.atom target) ((u ++ v) ++ w) := by
  rw [e.append, e.append, builds_sound l, builds_sound m, builds_sound r] at eq
  change e.mul (e.mul a b) c = target at eq
  subst target
  exact Builds.three l m r known

private theorem plug_from_parts (cert : Certificates e h tab plan) {A : N} {u v : Word T}
    (d : Head h A u v) (l : Ready e tab (plan.mode A).first u)
    (r : Ready e tab (plan.mode A).second v)
    (finiteGapCase : plan.mode A = .finiteGaps → Plug e tab plan A u v) : Plug e tab plan A u v := by
  intro t requested w middle
  cases modeEq : plan.mode A with
  | finiteGaps => exact finiteGapCase modeEq t requested w middle
  | finiteValues =>
    rw [modeEq] at l r
    exact triple_to l middle r (full_value cert d requested middle) (cert.knownResult requested)
  | coordinates p q r' s =>
    rw [modeEq] at l r
    have arrow := Builds.edge (cert.bridge modeEq requested) middle
    have path := Builds.join (Builds.join (p := p) (q := q) l arrow) (r := s) r
    have target := cert.valueResult d requested
    rw [← target]
    exact Builds.finish path (target ▸ cert.knownResult requested)

def Simulates (e : Evaluation T G) (tab : Table G Q) (plan : Plan N G Q)
    (A : N) (u v : Word T) : Prop :=
  Ready e tab (plan.mode A).first u ∧ Ready e tab (plan.mode A).second v ∧
    Plug e tab plan A u v

theorem head_simulates (cert : Certificates e h tab plan) {A : N} {u v : Word T}
    (tree : Head h A u v) : Simulates e tab plan A u v := by
  induction tree with
  | @terminal A a b rule =>
    obtain ⟨fl, fr⟩ := cert.terminal rule
    have rawL := leaf_atom (e := e) (tab := tab) a
    have rawR := leaf_atom (e := e) (tab := tab) b
    have l := place_one rawL fl
    have r := place_one rawR fr
    refine ⟨l, r, plug_from_parts cert (.terminal rule) l r ?_⟩
    intro _ t requested w middle
    exact triple_to rawL middle rawR (full_value cert (.terminal rule) requested middle)
      (cert.knownResult requested)
  | @left A B C u v x y rule b c ihB ihC =>
    obtain ⟨reqB, fl, fr, next⟩ := cert.left rule b c
    have flat := flatten_pair ihB.2.2 reqB
    have l := place_two flat ihC.1 fl
    have r := place_one ihC.2.1 fr
    refine ⟨l, r, plug_from_parts cert (.left rule b c) l r ?_⟩
    intro modeEq t requested w middle
    have inner := ihC.2.2 t (next modeEq t requested) w middle
    have value := full_value cert (.left rule b c) requested middle
    simpa only [List.append_assoc] using concat_to flat inner
      (by simpa only [List.append_assoc] using value) (cert.knownResult requested)
  | @right A B C u v x y rule b c ihB ihC =>
    obtain ⟨reqC, fl, fr, next⟩ := cert.right rule b c
    have flat := flatten_pair ihC.2.2 reqC
    have l := place_one ihB.1 fl
    have r := place_two ihB.2.1 flat fr
    refine ⟨l, r, plug_from_parts cert (.right rule b c) l r ?_⟩
    intro modeEq t requested w middle
    have inner := ihB.2.2 t (next modeEq t requested) w middle
    have value := full_value cert (.right rule b c) requested middle
    simpa only [List.append_assoc] using concat_to inner flat
      (by simpa only [List.append_assoc] using value) (cert.knownResult requested)
  | @wrap A B C u v x y rule b c ihB ihC =>
    obtain ⟨fl, fr, next⟩ := cert.wrap rule b c
    have l := place_two ihB.1 ihC.1 fl
    have r := place_two ihC.2.1 ihB.2.1 fr
    refine ⟨l, r, plug_from_parts cert (.wrap rule b c) l r ?_⟩
    intro modeEq t requested w middle
    obtain ⟨reqC, reqB⟩ := next modeEq t requested
    have inner := ihC.2.2 t reqC w middle
    have outer := ihB.2.2 (plan.result C t) reqB _ inner
    have value := full_value cert (.wrap rule b c) requested middle
    have sameWord := as_atom outer
    change Builds e tab (.atom (e.value _)) _ at sameWord
    simp only [List.append_assoc] at value sameWord ⊢
    rw [value] at sameWord
    exact sameWord

theorem start_complete (cert : Certificates e h tab plan) (start : N)
    (requested : e.one ∈ plan.gaps start) (root : plan.result start e.one = e.one)
    {u v : Word T} (tree : Head h start u v) : Builds e tab (.atom e.one) (u ++ v) := by
  have fill := (head_simulates cert tree).2.2 e.one requested [] Builds.empty
  simpa [root] using fill

/-- A finite instance has finite terminal and head alphabets and finitely many
path states. The finite grammar for checked edge languages is external here. -/
theorem word_problem_eq {letters states : Nat} {A : Type}
    {eval : Evaluation (Fin letters) G} {rules : HeadRules A (Fin letters)}
    {table : Table G (Fin states)} {config : Plan A G (Fin states)}
    (cert : Certificates eval rules table config) (start : A)
    (requested : eval.one ∈ config.gaps start) (root : config.result start eval.one = eval.one)
    (original : ∀ w, eval.value w = eval.one →
      ∃ u v, Head rules start u v ∧ u ++ v = w) (w : Word (Fin letters)) :
    Builds eval table (.atom eval.one) w ↔ eval.value w = eval.one := by
  constructor
  · intro d
    exact builds_sound d
  · intro identity
    obtain ⟨u, v, tree, rfl⟩ := original w identity
    exact start_complete cert start requested root tree

/-- Finiteness of the label and state sets alone does not imply that the
checked path languages are context free. With one state and all the letter
values as loops, the checked identity language is the full word problem. -/
def oneState (atoms : List G) : Table G Unit where
  atoms := atoms
  edge := fun _ a _ => a ∈ atoms

theorem one_state_paths (eval : Evaluation T G) (atoms : List G)
    (unitKnown : eval.one ∈ atoms) (letterKnown : ∀ x, eval.value [x] ∈ atoms) (w : Word T) :
    Builds eval (oneState atoms) (.path () () (eval.value w)) w := by
  induction w with
  | nil =>
    rw [eval.empty]
    exact Builds.edge unitKnown Builds.empty
  | cons x xs ih =>
    have first : Builds eval (oneState atoms) (.path () () (eval.value [x])) [x] :=
      Builds.edge (letterKnown x) (Builds.letter x)
    have both := Builds.join first ih
    rw [← eval.append] at both
    exact both

theorem one_state_identity (eval : Evaluation T G) (atoms : List G)
    (unitKnown : eval.one ∈ atoms) (letterKnown : ∀ x, eval.value [x] ∈ atoms) (w : Word T) :
    Builds eval (oneState atoms) (.atom eval.one) w ↔ eval.value w = eval.one := by
  constructor
  · exact builds_sound
  · intro eq
    have path := one_state_paths eval atoms unitKnown letterKnown w
    rw [eq] at path
    exact Builds.finish path unitKnown

end MullerSchupp.HeadSimulation
